# Kernel axiom audit

Lean reported dependencies for 15 distinct declarations in 15 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `HadwigerThreeClasses.Paper.corollary_1_2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `HadwigerThreeClasses.Paper.corollary_1_8_cliques` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `HadwigerThreeClasses.Paper.corollary_1_8_comparable` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `HadwigerThreeClasses.Paper.theorem_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `HadwigerThreeClasses.Paper.theorem_1_3` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `HadwigerThreeClasses.Paper.theorem_1_3_volume` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `HadwigerThreeClasses.Paper.theorem_1_4` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `HadwigerThreeClasses.Paper.theorem_1_5_measure` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `HadwigerThreeClasses.Paper.theorem_1_5_rigidity` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `HadwigerThreeClasses.Paper.theorem_1_6` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `HadwigerThreeClasses.Paper.theorem_1_7` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `HadwigerThreeClasses.Paper.theorem_1_9_balanced` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `HadwigerThreeClasses.Paper.theorem_1_9_fourlevel` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `HadwigerThreeClasses.Paper.theorem_6_1` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `HadwigerThreeClasses.Paper.theorem_9_1` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
