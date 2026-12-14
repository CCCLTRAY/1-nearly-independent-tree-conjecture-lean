# One induced edge in a tree

Lean 4 proof of [Dossou-Olory and Andriantiana, Conjecture 1](https://arxiv.org/pdf/2510.23670#page=10).
Among trees on n ≥ 4 vertices, subdividing one edge of the star on n − 1 vertices maximizes the mean size of a vertex set inducing exactly one edge.

Run `lean Tree.lean` with Lean 4.24.0. Only `Init` is imported.

## Statement

Choose a root and order the children arbitrarily. An `F` is its forest of children, encoded by first child and next sibling. Thus the tree has `size t + 1` vertices. The extremizer `R k` has k short arms and one arm of length two, rooted at its long tip.

The formalization uses the counting recurrence directly. A weight records the number of choices and the sum of twice the selected size minus the order. In `dp`, the two rows correspond to zero or one induced edge and the two columns to the parent being absent or present. A branch charges its own vertex and the edge to its parent. Combining siblings multiplies counts and discards choices with more than one edge. Closing the root gives `score`.

Hence the mean is $n/2+d/(2c)$ for count $c$ and centered sum $d$. The theorem `positive` gives $c>0$ and `extremal` compares the means by cross multiplication. The statement uses rooted ordered trees and this recurrence directly. It does not formalize the translation from a separate graph library or classify equality cases.

## Proof

Partition by the unique induced edge. Every free vertex contributes at most 1/2 on average. A surviving edge improves this bound by 1/3 since its endpoints have at most two singleton choices besides the empty choice. The lemmas `flat` and `sharp` encode the deficit. Rerooting in `bound` handles each edge in context.

Unless the score already equals that of the subdivided star, the mean is at most $n/2+1/6$. The explicit `formula` beats this for n ≥ 10. For orders 4 through 9, `complete` and `small` give an exhaustive Lean kernel check over ordered shapes.
