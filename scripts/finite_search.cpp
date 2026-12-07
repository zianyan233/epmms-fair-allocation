// Exact bundle-assignment feasibility for small inventories with three good types.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using Vec = std::array<int,3>;
using List = std::vector<int>;
const std::vector<Vec> library = {
    {1,2,4}, {1,4,2}, {2,1,4}, {2,4,1}, {4,1,2}, {4,2,1},
    {9,4,10}, {4,9,10}, {8,7,10}, {7,3,10}
};

class Inventory {
    int n, full;
    std::vector<Vec> shapes;
    std::vector<List> parts, values, shares, witnesses;
    List types, chosen;
    bool fits(int x, int remaining) const {
        for (int k=0; k<3; ++k)
            if (shapes[x][k] > shapes[remaining][k]) return false;
        return true;
    }
    bool accepts(int type, int own, int other) const {
        return values[type][own] >= shares[type][own+other];
    }
    bool compatible(int i, int x) const {
        for (int j=0; j<i; ++j)
            if (!accepts(types[i],x,chosen[j]) || !accepts(types[j],chosen[j],x))
                return false;
        return true;
    }
    bool extend(int i, int remaining) {
        int lower = i>0 && types[i-1]==types[i] ? chosen[i-1] : 0;
        if (i+1==n) {
            chosen[i]=remaining;
            return remaining>=lower && compatible(i,remaining);
        }
        for (int x : parts[remaining]) {
            if (x<lower || !compatible(i,x)) continue;
            chosen[i]=x;
            if (extend(i+1,remaining-x)) return true;
        }
        return false;
    }
    bool feasible() {
        for (const auto& allocation : witnesses) {
            bool valid=true;
            for (int i=0; i<n && valid; ++i)
                for (int j=0; j<n; ++j)
                    if (i!=j && !accepts(types[i],allocation[i],allocation[j])) {
                        valid=false;
                        break;
                    }
            if (valid) return true;
        }
        if (!extend(0,full)) return false;
        witnesses.push_back(chosen);
        return true;
    }
    void profiles(int i, int first) {
        if (i==n) {
            ++tested;
            if (!feasible()) ++failures;
            return;
        }
        for (int t=first; t<int(library.size()); ++t) {
            types[i]=t;
            profiles(i+1,t);
        }
    }
public:
    int tested=0, failures=0;
    Inventory(int agents, Vec cap): n(agents), types(n), chosen(n) {
        for (int a=0; a<=cap[0]; ++a)
            for (int b=0; b<=cap[1]; ++b)
                for (int c=0; c<=cap[2]; ++c) shapes.push_back({a,b,c});
        full=int(shapes.size())-1;
        parts.resize(full+1);
        for (int u=0; u<=full; ++u)
            for (int x=0; x<=u; ++x)
                if (fits(x,u)) parts[u].push_back(x);
        for (const auto& row : library) {
            List v, mu(full+1);
            for (auto x : shapes) v.push_back(std::inner_product(x.begin(),x.end(),row.begin(),0));
            for (int u=0; u<=full; ++u)
                for (int x : parts[u]) mu[u]=std::max(mu[u],std::min(v[x],v[u-x]));
            values.push_back(v);
            shares.push_back(mu);
        }
        profiles(0,0);
    }
};

int main() {
    for (int n : {3,4}) {
        int total=0, failed=0, inventories=0;
        for (int m=6; m<=10; ++m)
            for (int a=1; a<m-1; ++a)
                for (int b=1; b<m-a; ++b) {
                    Inventory casework(n,{a,b,m-a-b});
                    total+=casework.tested;
                    failed+=casework.failures;
                    ++inventories;
                }
        std::cout << "n=" << n << ", m=6..10, inventories=" << inventories
                  << ", valuation multisets x inventories=" << total
                  << ", profiles without exact PMMS=" << failed << "\n";
    }
}
