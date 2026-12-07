# End-to-end audit for Paper 9

For any positive number of agents, any number of goods, and any nonnegative additive valuation profile, `EndToEnd.algorithm_certified` proves both fairness tests for the partitions returned by `EndToEnd.algorithm`. Its hypothesis on the real parameter is `β ∈ Set.Icc (14/15 : ℝ) 1`. The PMMS factor is exactly `4 / (2 + 3 * β)`. The theorem also identifies each observer's own part in her witness with her actual bundle. The separate epistemic predicates follow in `EndToEnd.end_to_end`.

## Raw objects and quantifiers

All symbols below belong to `EndToEnd` unless a different namespace is given.

| Paper object | Lean representation |
| --- | --- |
| Agents and goods | `Fin n` and `Fin m`, with `[NeZero n]` for the construction. The item type may be empty. |
| Nonnegative additive valuation | `Valuation n m` gives each agent an `NNReal` singleton value for every good. `row` coerces those values to the reals and `total` sums them over a finite bundle. |
| Complete labeled partition | `Allocation n m` maps every good to its owner. `bundle` is an owner's fiber. `complete_allocation` proves unique ownership, and `bundle_disjoint` proves disjointness for distinct owners. Empty bundles are permitted. |
| Two-way maximin share | `share` takes the maximum over the entire powerset of the union, using the smaller of the two complementary cut values. `share_attained` and `cut_le_share` give the two directions needed in cut arguments. |
| Pairwise tests | `pmmsAt` compares the observer's bundle with every distinct rival using that share. `efxAt` tests deletion of every rival good, including goods the observer values at zero. `PMMS` and `EFX` quantify these predicates over all observers. Both tests use multiplication, so a zero benchmark poses no division issue. |
| Epistemic tests | `EPMMS` and `EpistemicEFX` (also named `isAlphaEPMMS` and `isBetaEpistemicEFX`) quantify a complete allocation for each observer and require the observer's own part to equal her actual bundle as a set of goods. |
| Joint output | `Output` holds the actual allocation and a function from observers to complete witness allocations. `Certified` checks both tests against the same witness for every rival of a given observer. |

## Theorem-by-theorem correspondence

| Result in paper order | Lean declarations | What Lean checks |
| --- | --- | --- |
| Theorem 1, General additive goods (`thm:general`) | `general_additive_goods`, `algorithm_certified`, `complete_allocation` | The output at β = 14/15 carries one partition per observer certifying 5/6-EPMMS and 14/15-EEFX. |
| Theorem 2, Identical rankings (`thm:ordered`) | `initialBundles`, `initial_invariant`, `rotated_invariant`, `appended_invariant`, `runInsertions`, `orderedResult`, `commonRanking` | The constructed allocation on commonly ordered positions has both global PMMS and EFX. `commonRanking` restores arbitrary input labels given a common ordering permutation. The proof covers padding and the one-agent case. |
| Lemma 3, Invariant (`lem:invariant`) | `Invariant`, `rotated_values`, `initial_invariant`, `rotated_invariant`, `appended_invariant`, `fewer_debts`, `debts_bound`, `rotation_bound`, `source_of_no_cycle`, `clearCycles` | Each rotation weakly increases own values and strictly improves moved agents. Insertion enlarges one bundle. Every stage satisfies β-EFX and the twice-next-item bound. Every rotation removes at least one counted observer–bundle pair. There are at most n(n−1) rotations between insertions, and an acyclic graph has a source. |
| Lemma 4, Adding own goods (`lem:add`) | `share_add_le`, `adding_own_goods` | Restricting an optimal enlarged cut bounds the increase in share by the added value. The original PMMS comparison survives the addition. |
| Lemma 5, A pair satisfying exact EFX (`lem:local`) | `optimal_cut`, `Cut.meet`, `pair_le`, `local_efx_cut` | From disjoint finite bundles, a least rival good, and either of the paper's two hypotheses on own goods, the actual two-way share satisfies the 5/6 bound. |
| Corollary 6, Transfer (`cor:transfer`) | `orderedValues`, `pickPrefix`, `top_remaining`, `matchPrefix`, `sortOutside`, `replacement`, `recover_certified`, `algorithm_certified`, `end_to_end` | Each position owner takes her favorite remaining good. The proof constructs a bijection for each observer, sorts the outside replacements, transports arbitrary cuts, and checks every rival deletion. This transfers the entire curve with a common witness for both tests. |
| Theorem 7, Strict ranking and unique optimum (`thm:counter`) | `Thirteen.strict_common_order`, `Thirteen.winning_table`, `Thirteen.winning_score`, `Thirteen.unique_optimum`, `Thirteen.optimal_pmms_factor`, `Thirteen.no_exact_pmms` | For the table's integer rows as a raw valuation, the displayed allocation attains 333691/334720, every allocation satisfying that factor equals it, and no allocation satisfies a larger factor. All six directed shares of the winning allocation are checked. |

## Construction and proof details

The ordered run uses zero-based positions. For the least feasible split `k`, a paired slot with first index `a` has second index `2*n-1-a`. `failed_pair` and `initialBundles` prove that all ineligible agents can receive singletons and that the remaining singleton slots can be filled by qualified recipients. The run appends positions through `max m (2*n+1)` goods in total. `orderedResult` restricts ownership back to `Fin m` and proves fairness using zero value outside the original range.

A cycle is a permutation with one nontrivial cycle whose moved agents follow strict threshold edges. The recursion in `clearCycles` uses the cardinality of `debts` on *fixed bundle labels* while ownership changes. The PMMS induction records whether a given rival is an original seed, already meets the half-total bound, or has a heavy predecessor. `exchanged_heavy` works with an optimal cut of the received bundle and this rival. Updating this information at each rotation establishes the last-exchange argument without having to reconstruct past ownership from the final allocation.

The picking permutation orders ties by original good index through `Tuple.sort` on the dual order of values. `matchPrefix` matches each owned position with its actual pick in the observer's ranking. `sortOutside` arranges the outside replacements in rank order and proves they are still weakly later than the positions they replace. `revalue_pair` bounds the loss on either side of a transported cut by the observer's total gain on own goods.

For Theorem 7, `Thirteen.natShare` evaluates the maximum over all cuts of the winning pairs using natural numbers. `Thirteen.real_share` identifies this with the raw real-valued share. The upper bound uses a ternary tree over possible owners of successive goods. At a pruning leaf the checker gives an observer all remaining goods and compares that enlarged bundle with the goods already fixed for one rival. A specific two-way cut still violates the target factor. `Thirteen.improve_pair` and `Thirteen.rejection_sound` justify pruning every completion of that partial assignment. The remaining complete leaf must have the three winning masks. The elaborator supplies candidate cut masks, and Lean's kernel checks the tree with `Thirteen.certificate_valid`. The proof of `Thirteen.checked_tree_sound` follows the branch of an arbitrary raw allocation.

## Scope

The allocation is a mathematical Lean function on real-valued input. It uses classical selection for finite choices of initialization recipients, eligible cycles, sources, and extrema. The proof constructs the output through the paper's steps. The checked operation bound is the rotation bound. A machine-level polynomial running time, the paper's overall arithmetic-operation estimate, and the bit-complexity estimate for rational input are outside the formalization.

The five-good illustration, the four other finite optima in the replay table, the three-type search, and the six-agent quadratic-field replay are separate examples or computational reports. Their exact checks remain in the separate computational suite. The comparisons with previously published approximation factors are scalar results in the existing `EpmmsFairAllocation` namespace, including `tradeoff_bounds`, `tradeoff_points`, `exact_baseline_comparison`, and `common_level_gain`. The open questions in the paper remain open.

## Kernel verification

The verification log records the requested command, its complete output, and the exit status. Each explicitly declared theorem in the standalone source has a corresponding `#print axioms` line. The transcript also checks the proof-carrying algorithm definitions.

The standalone check exited with status 0. Lean printed axiom dependencies for all 74 explicit theorems and 10 construction definitions. The verbatim dependency lines follow.

<details>
<summary>Exact output of each axiom query</summary>

```text
'EndToEnd.total_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.total_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.item_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.share_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.cut_le_share' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.Cut.own_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.Cut.rival_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.Cut.sum_sides' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.optimal_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.half_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.share_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.adding_own_goods' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.pair_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.Cut.meet' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.local_efx_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.factor_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.least_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.le_least' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.threshold_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.scaled_of_sixth' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.Heavy.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.insertion_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.exchanged_heavy' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.source_of_no_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.rotated_values' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.fewer_debts' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.debts_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.rotation_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.seed_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.feasible_last' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.failed_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.seed_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.seed_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.singleton_share' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.seed_comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.initial_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.rotated_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.appended_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.share_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.share_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.revalue_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.bundle_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.padded_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.padded_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.ordered_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.top_remaining' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.mem_bundle' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.renamed_bundle' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.recover_certified' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.algorithm_certified' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.end_to_end' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.general_additive_goods' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.complete_allocation' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.Thirteen.strict_common_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.Thirteen.real_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.Thirteen.real_share' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.Thirteen.winning_table' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.Thirteen.winning_score' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.Thirteen.goods_or' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.Thirteen.goods_and' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.Thirteen.goods_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.Thirteen.remaining_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.Thirteen.maskValue_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.Thirteen.improve_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.Thirteen.Masks.add_get' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.Thirteen.agrees_next' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.Thirteen.rejection_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.Thirteen.winner_masks' depends on axioms: [propext]
'EndToEnd.Thirteen.checked_tree_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.Thirteen.branch_checked' depends on axioms: [propext]
'EndToEnd.Thirteen.certificate_valid' depends on axioms: [propext]
'EndToEnd.Thirteen.unique_optimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.Thirteen.optimal_pmms_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.Thirteen.no_exact_pmms' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.initialBundles' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.clearCycles' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.runInsertions' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.orderedResult' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.pickPrefix' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.matchPrefix' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.sortOutside' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.replacement' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.commonRanking' depends on axioms: [propext, Classical.choice, Quot.sound]
'EndToEnd.algorithm' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>
