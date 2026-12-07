// Enumerate all 3^m labelled allocations and all two-way cuts of each union.
// The supplied instances have m <= 15 and every value sum is < 10^7.
// Cross-products of two such sums fit in signed 64-bit integers.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using Row = std::vector<int>;
using Profile = std::array<Row, 3>;
using Bundles = std::array<int, 3>;

struct Ratio {
    int own;
    int share;
};

bool less_than(Ratio x, Ratio y) {
    return std::int64_t(x.own)*y.share < std::int64_t(y.own)*x.share;
}

struct Shares {
    Row sum;
    Row share;
    explicit Shares(const Row& row) : sum(1 << row.size()), share(sum.size()) {
        for (int u = 1; u < int(sum.size()); ++u) {
            sum[u] = sum[u & (u-1)] + row[__builtin_ctz(u)];
            // Fix the least-index good on the complement side.
            const int free = u & (u-1);
            for (int s = free; ; s = (s-1) & free) {
                share[u] = std::max(share[u], std::min(sum[s], sum[u]-sum[s]));
                if (s == 0) break;
            }
        }
    }
};

void verify(const std::string& label, bool ordered, const Profile& rows) {
    const int m = rows[0].size(), full = (1 << m)-1;
    for (const auto& row : rows) {
        assert(int(row.size()) == m && m <= 15);
        assert(*std::min_element(row.begin(), row.end()) > 0);
        if (ordered) for (int j = 1; j < m; ++j) assert(row[j-1] > row[j]);
        assert(std::accumulate(row.begin(), row.end(), 0) < 10000000);
    }
    std::vector<Shares> tables;
    for (const auto& row : rows) tables.emplace_back(row);
    Ratio best{0,1};
    Bundles witness{};
    int visited = 0, ties = 0, exact = 0;
    for (int a = 0; a <= full; ++a) {
        const int other = full ^ a;
        for (int b = other; ; b = (b-1) & other) {
            const Bundles bundles{a,b,other^b};
            Ratio score{1,1}; // Cap at one. Every reported instance is strictly below one.
            for (int i = 0; i < 3; ++i) {
                for (int j = 0; j < 3; ++j) {
                    if (i == j) continue;
                    const int mu = tables[i].share[bundles[i] | bundles[j]];
                    const Ratio r{tables[i].sum[bundles[i]],mu};
                    if (mu && less_than(r, score)) score = r;
                }
            }
            ++visited;
            if (score.own == score.share) ++exact;
            if (less_than(best, score)) {
                best = score;
                witness = bundles;
                ties = 0;
            }
            if (!less_than(score,best)) ++ties;
            if (b == 0) break;
        }
    }
    int expected = 1;
    for (int j = 0; j < m; ++j) expected *= 3;
    assert(visited == expected && exact == 0);
    const int divisor = std::gcd(best.own, best.share);
    std::cout << label << ": m=" << m << ", allocations=" << visited << ", optimum="
              << best.own/divisor << "/" << best.share/divisor << ", maximizers=" << ties
              << ", exact allocations=" << exact << ", witness masks=";
    for (int x : witness) std::cout << " " << x;
    std::cout << "\n";
    for (int i = 0; i < 3; ++i) {
        std::cout << "  agent " << i+1 << " own=" << tables[i].sum[witness[i]] << ", shares in opponent order=";
        for (int j = 0; j < 3; ++j) if (i != j)
            std::cout << " " << tables[i].share[witness[i] | witness[j]];
        std::cout << "\n";
    }
}

// A short construction from the Gölz quantitative seed. Shift one common
// suborder, introduce four nearly equal goods, then use a single column permutation.
Profile shifted_seed() {
    Profile rows{
        Row{1,3,4,5,8,14,16,18,23},
        Row{10,2,15,6,8,22,31,30,32},
        Row{14,2,22,13,15,27,42,38,48}
    };
    const std::array<int,3> base{41,68,86};
    for (int i = 0; i < 3; ++i) {
        for (int j : {0,2,5,6,8}) rows[i][j] += base[i];
        for (int& x : rows[i]) x *= 10;
        for (int k = 0; k < 4; ++k) rows[i].push_back(10*base[i]+k);
    }
    Row order(13);
    std::iota(order.begin(),order.end(),0);
    std::sort(order.begin(),order.end(),[&](int a, int b){ return rows[0][a]>rows[0][b]; });
    Profile ordered;
    for (int i = 0; i < 3; ++i)
        for (int j : order) ordered[i].push_back(rows[i][j]);
    return ordered;
}

int main() {
    // Columns are in decreasing common order in all ordered instances.
    verify("Feldman-Nissan Thm 5.1", true, {
        Row{48548,48001,48000,12084,12001,12000,3116,3001,3000,572,532,152,88,80,8},
        Row{48532,48001,48000,12004,12001,12000,3004,3001,3000,636,560,140,60,32,8},
        Row{48536,48001,48000,12080,12001,12000,3112,3001,3000,540,532,160,52,44,8}});
    verify("Strict common ranking", true, {
        Row{121154,119171,115199,111239,110258,101336,68491,68484,68477,49692,36616,29881},
        Row{118439,115585,113573,110712,109711,92263,70867,70860,70853,55293,41709,30134},
        Row{121108,120125,115134,106182,101074,99070,71080,71073,71066,54017,41066,29004}});
    verify("Strict common ranking", true, {
        Row{138661,125675,119176,97518,88820,87768,87761,87754,87747,40090,19516,10817,8699},
        Row{131921,129821,117678,107638,102384,86539,86532,86525,86518,42225,11086,9007,2124},
        Row{135791,129484,113676,108412,99995,85280,85273,85266,85259,40004,15779,13662,2117}});
    verify("Shifted nine-good seed", true, shifted_seed());
    verify("Nine-good unrestricted", false, {
        Row{4703,39948,16687,48865,89337,171359,177245,187496,264359},
        Row{58827,9195,99687,40617,49755,144753,199135,194389,203642},
        Row{63340,9132,99455,58774,67906,122166,190130,171985,217114}});
}
