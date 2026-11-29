# The cost of the row-major minimum

The canonical word in `CanonicalWord.lean` first encodes the vertex count, then minimizes the row-major adjacency bits over all permutations, with zero preceding one. Although this word characterizes isomorphism, computing it in deterministic polynomial time would give a deterministic polynomial-time algorithm for CLIQUE. The argument below applies specifically to ordinary row-major order. The index order matters here. Babai and Luks explicitly distinguish their hardness result for another order from the ordinary lexicographic order in their list of questions. [Canonical Labeling of Graphs, §6](https://ix.cs.uoregon.edu/~luks/CanLabel.pdf)

## Encoding an arbitrary graph

Let $H$ be a simple graph on $n>0$ vertices with $m$ edges. Construct a split graph $S$ with an independent vertex set $R$ of size $n$. Each vertex of $R$ represents a vertex of $H$. All other vertices form a clique $C$. Use the following incidences between the two sets.

* For each edge of $H$, create one column vertex incident to its two endpoints in $R$.
* For each $u$ in $R$, create $n-\\deg_H(u)$ private column vertices, each incident only to $u$ in $R$.
* Add $n+3$ filler column vertices having no neighbors in $R$.

Every vertex in $R$ has degree exactly $n$ in $S$. There are $n^2-m+2n+3$ vertices in all. Two distinct vertices in $R$ represent an edge of $H$ precisely when they have a common neighbor in $C$.

## Comparing prefixes in row-major order

Fix the first $t$ labels. For each remaining vertex, form the bit vector recording its adjacency to those first $t$ vertices in label order. To minimize the completed first $t$ rows, the remaining vertices must be ordered by these vectors, zeros first. Swapping an inverted pair improves the first differing row. Permuting inside a group with the same vector preserves every entry of the first $t$ rows. Call these groups buckets.

Suppose the first $t<n$ labels belong to $R$. The first remaining bucket has the all-zero vector. It contains every unused row vertex and every filler. Only a member of this bucket can receive the next label in a minimum ordering. For any such choice the initial entries of the next row, including its diagonal, are zero. Within each remaining bucket the zeros in the new row can again be placed first. Thus a strict reduction in the number of ones in the remainder of the first bucket strictly improves this row, independently of later buckets.

A column candidate has at least $n+2$ neighbors in that bucket, from the fillers alone. A row candidate has at most $n$. Induction starting at the empty prefix shows that the first $n$ labels of a minimum ordering are row vertices.

Let $T$ consist of the already selected rows. A remaining row $u$ has exactly
$$
n-|N_H(u)\\cap T|
$$
neighbors in the all-zero bucket. Indeed, the only column that $u$ shares with a particular earlier row $s$ is the edge column for $\\{s,u\\}$, when that edge exists. Distinct earlier rows account for distinct such columns.

## Reading the maximum clique size

All ordered $t$-cliques in $H$ admit the same minimized rectangle of first $t$ rows in $S$. Their leading $t$-by-$t$ block is zero. In the suffix, each signature supported on two of the $t$ positions occurs once, each singleton signature occurs $n-(t-1)$ times, and no larger support occurs. The remaining vertices have the zero signature. Sorting these signatures gives the same rectangle in every case.

Now suppose the minimum ordering has selected a clique of size $t$ and chooses a row that fails to extend it, while $H$ contains a clique of size $t+1$. Place the first $t$ vertices of that larger clique first. They attain the identical first $t$ rows just described, and its next vertex can occupy the next label inside the zero bucket. Its next row has $n-t$ ones in the rest of that bucket. The failed extension has at least $n-t+1$. Sorting the new row within the buckets makes the larger-clique ordering strictly smaller, a contradiction. This comparison also covers a selected clique that is maximal but smaller than some other clique.

Consequently the longest initial sequence of row vertices that is a clique in the decoded $H$ has length $\\omega(H)$. Given the minimum word for $S$, discard its fixed vertex-count header and read its square adjacency matrix. Scan the first $n$ rows, stopping when a pair lacks a common column neighbor. Construction and decoding take polynomial time, and the empty input can be handled separately.

This is a paper reduction. As a finite check, an independent prefix minimizer agreed with exhaustive clique search on all 1,099 labeled inputs of orders one through five. No complexity lower bound for graph-isomorphism decision follows from the reduction. A complete invariant chosen by another rule, or a joint alignment of two inputs, can avoid computing this minimum.
