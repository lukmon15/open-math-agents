# Quadratic alignment and a strict local minimum

For graphs of the same order, write their zero-one adjacency matrices as $A,B$. For a doubly stochastic matrix $X$, consider the entrywise error $L(X)=\sum_{ij}|A_{ij}-(XBX^T)_{ij}|$. There is a permutation with zero error precisely when the graphs are isomorphic. This section asks whether one can find a sufficiently accurate fractional $X$ and round it to that permutation. [Ramana, Scheinerman, and Ullman, *Fractional isomorphism of graphs*](https://www.sciencedirect.com/science/article/pii/0012365X94902410)

## How accurate a matrix suffices

For $n>0$, retain the entries of a rational doubly stochastic $X$ at least $1/n^2$. These entries contain a perfect matching. Otherwise some $s$ rows would have retained neighbors in fewer than $s$ columns. Those columns receive at most $s-1$ units in total, leaving at least one unit to pass through discarded entries from the $s$ rows. Even $n^2$ discarded entries carry strictly less than one unit.

For each $i,j$, the absolute error is the sum of the nonnegative weights $X_{ik}X_{jl}$ for which $A_{ij}\ne B_{kl}$. A mismatch under any retained perfect matching would therefore contribute at least $1/n^4$ to one entry. If every entry's error is strictly below this threshold, every such matching gives an isomorphism. An isomorphism itself supplies a rational matrix with zero error. The empty input has the unique empty matching. Lean checks this equivalence against the site's Boolean predicate on equal orders. A bipartite matching algorithm suffices once $X$ is given. Finding $X$ on arbitrary isomorphic inputs remains open here. [Hall bound](QuadraticMatching.lean) · [Absolute-error identity](QuadraticResidual.lean) · [Decision equivalence](QuadraticDecision.lean)

For aggregate error, a November 2026 preprint proves that every Birkhoff decomposition of $X$ has a constituent permutation with mismatch count at most $2L(X)$. Its Theorem 15 gives NP-hardness for optimizing the full fractional distance. The zero-error decision problem asks a weaker question. Our separate Lean proof gives a factor of three for independent draws from an explicitly supplied weighted permutation family, using the triangle inequality for counts of mismatches. [Breitung, Gervens, and Grohe, Theorems 6 and 15](https://arxiv.org/html/2611.05048) · [Three-term rounding bound](QuadraticRounding.lean)

## A false minimum even with the intertwining constraint

The following argument is on paper. It treats a connected, regular graph compared to itself and imposes both double stochasticity and $CX=XC$ throughout. The latter constraint preserves every valid isomorphism to itself.

Take $F=K_{5,5}$. For $H$, replace each vertex of a five-cycle by two adjacent vertices, and join consecutive pairs by all four possible edges. Both graphs are connected, 5-regular and have ten vertices. Let $A$ be the adjacency matrix of their disjoint union, $M=I+A$, and $C=J-M$, the adjacency matrix of its complement. The graph with adjacency $C$ is connected, since it contains all edges between the two components, and has degree 14. In the following formulas $J$ has the size of the matrix it occurs in.

The matrices $H$ and $H+5I$ (using $H$ also for its adjacency matrix) are invertible. On vectors antisymmetric within each pair, $H$ acts as $-I$. On pair-constant vectors it acts as $I+2A_{C_5}$. This last integer matrix has odd determinant since it is the identity modulo two. Adding $5I$ makes it strictly diagonally dominant on the pair-constant subspace, and invertible on the antisymmetric subspace as well.

A doubly stochastic $Y$ satisfying $F Y=Y H$ must have all entries $1/10$. Within either part of $F$, all rows of $FY$ are identical. Invertibility of $H$ forces all rows of $Y$ in that part to coincide. Write $u,v$ for the two resulting row vectors. They satisfy $uH=5v$ and $vH=5u$, so $(u-v)(H+5I)=0$ gives $u=v$. Each column sums to one.

Any doubly stochastic $X$ commuting with $C$ commutes with $A$ because $XJ=JX=J$. Each of its four ten-by-ten blocks has constant row and column sums. For example, a block $Z$ intertwining two connected 5-regular factors satisfies $A_1 Z\mathbf{1}=5Z\mathbf{1}$. Every coordinate of $Z\mathbf{1}$ averages its neighbors, so a maximum propagates across the factor. Transposition gives the column assertion. The blocks are square, so their row and column sums coincide. Double stochasticity then forces the two diagonal blocks to have the same row sum $t$, and the off-diagonal blocks to have row sum $1-t$.

Let $X_*$ have zero diagonal blocks and off-diagonal blocks $J/10$. It is doubly stochastic and commutes with $A$. The uniqueness calculation for $Y$ and its transpose forces every feasible $X$ with $0<t<1$ to have the form $(1-t)X_*+tD$ with $D$ block diagonal and doubly stochastic. At $t=0$ the unique feasible matrix is $X_*$. At $t=1$ all feasible matrices are block diagonal.

Because $XJX^T=J$, the error on $C$ equals the error on $M$. The latter is zero-one, has 120 ones, and $XMX^T$ has the same total entry sum. Consequently
$$
L(X)=240-2\langle M,XMX^T\rangle=240-2\|MX\|_F^2,
$$
where the second equality uses $MX=XM$. Each nonzero block of $MX_*$ equals $6J/10$, giving $\|MX_*\|_F^2=72$. Right multiplication by a doubly stochastic matrix contracts the Frobenius norm, by Jensen's inequality in each column and the row-sum condition. Hence $\|MD\|_F^2\le120$. The supports of $MX_*$ and $MD$ are disjoint, so
$$
L(X)-L(X_*)\ \ge\ 288t-384t^2.
$$

Thus $X_*$ has cost **96**, the identity has cost **0**, and every feasible $X$ with $0<t<3/4$ has cost strictly greater than 96. The mass $t$ is continuous in $X$, which makes $X_*$ a strict local minimum in the entire feasible polytope. A method that accepts only local decreases can fail on this yes-instance. This argument leaves open global algorithms for finding a matrix below the rounding threshold.

The estimate also gives an exact barrier height along continuous feasible paths to the identity. Every path crosses $t=3/8$, where the error is at least 150. Taking $D=I$ attains the lower bound all along the segment, including at $t=3/8$.

### When the graph and its complement are both connected

There is a version in which the input cannot be split by taking the connected components of either the graph or its complement. Add a perfect matching between the ten vertices of $F$ and the ten vertices of $H$. In the matching's numbering the new adjacency matrix is
$$
K=\begin{pmatrix}F&I\\ I&H\end{pmatrix}.
$$
The resulting graph is connected and 6-regular, and its complement contains the connected graph $K_{10,10}$ minus a perfect matching.

Consider the polytope of doubly stochastic $X$ commuting with $K$. The matrix $X_*$ above still belongs to it. For a feasible matrix $X$, let $t$ be the sum of its entries in the two diagonal blocks, divided by 20. If $t=0$, both diagonal blocks vanish. The off-diagonal blocks are doubly stochastic and the commutation equations require the upper-right block to intertwine $F$ and $H$, and the lower-left block to intertwine $H$ and $F$. The preceding calculation forces both blocks to equal $J/10$. Thus $X_*$ is the unique point of this polytope with $t=0$.

Set $E(X)=\|KX\|_F^2$. On this polytope the error is $240-2E(X)$, by the zero-one and commutation calculation used for $M$. At $X_*$ one obtains $E(X_*)=52$ and error 136. The diagonal blocks of $K^2X_*$ equal $10J/10$; the off-diagonal blocks equal $26J/10$. For $\Delta=X-X_*$ the total change in the diagonal blocks is $20t$ and the change in the off-diagonal blocks is $-20t$. Hence
$$
E(X)-E(X_*)=2\langle K^2X_*,\Delta\rangle+\|K\Delta\|_F^2=-64t+\|K\Delta\|_F^2.
$$
There is a constant $b$ such that $\|K\Delta\|_F\le bt$ for every feasible $X$. Indeed the polytope is bounded and has finitely many vertices. Its face $t=0$ is the singleton $X_*$. On each other vertex $v$, take the ratio $\|K(v-X_*)\|_F/t(v)$, and take the maximum of those finitely many ratios. Convex decomposition and the triangle inequality then give the claim on the whole polytope. For sufficiently small positive $t$, the term $b^2t^2$ is strictly below $64t$. This proves a strict local minimum of positive error even on the connected and co-connected input. These examples concern local descent on the stated polytope. Other isomorphism invariants can constrain the search further.

### Commuting with every stable pair-color relation

There is a connected example in which adding all the linear intertwining equations from stable pair refinement still leaves a strict false minimum. Take $A$ to be the disjoint union of the rook and Shrikhande graphs, and take as input its simple complement $C=J-I-A$. Each factor is connected with strongly regular parameters $(16,6,2,2)$. They are nonisomorphic, as their numbers of four-cliques differ.

Let $W$ be block diagonal with two all-ones blocks. The four pair relations are the diagonal, an edge within a factor, a nonedge between distinct vertices within a factor, and a pair across the factors. Their indicator matrices span $I,A,W,J$. This space is closed under both entrywise multiplication and ordinary matrix multiplication: in particular $A^2=4I+2W$, $AW=WA=6W$, and $W^2=16W$. Within-factor nonedges and across-factor pairs are distinguished by their two versus zero common neighbors for $A$. Consequently these four relations give the stable pair colors. Complementing exchanges the initial edge and nonedge labels and leaves the stable partition unchanged. Any doubly stochastic commuter of $C$ already commutes with all four indicator matrices.

Put $M=I+A$. As before, the error on $C$ is $448-2E(X)$ with $E(X)=\|MX\|_F^2$. On the face with both diagonal blocks zero, choose a maximizer of $E$, with value $E_0$. The uniform off-diagonal blocks give $E_0\ge98$. Also $E_0<224$: equality would give zero error, so any perfect matching in the positive support would be a graph isomorphism. Since all support is across blocks, it would give an isomorphism between the two different factors. The invertibility of $M$ follows because the factors have nonprincipal adjacency eigenvalues $2,-2$. Hence $E$ is strictly convex. All its maximizers on this face are vertices, and each is isolated among the finitely many maximizers.

As in the ten-by-ten block calculation, the harmonicity of block row and column sums decomposes every feasible $X$ of diagonal mass $0<t<1$ into $(1-t)S+tD$ for feasible off-diagonal and diagonal matrices $S,D$. Thus $E(X)\le(1-t)^2E_0+224t^2$. This is strictly less than $E_0$ for $0<t\le1/2$ because $3E_0\ge294>224$. Each maximizing vertex of the off-diagonal face is therefore a strict local minimum of positive error in the entire polytope, even after imposing all the stable pair-color matrix commutations. This argument concerns constraints on one vertex-coupling matrix $X$. Stronger relaxations can introduce additional variables for joint matches of vertex pairs.

## Alternating row and column assignment

A separate kernel-checked example concerns the independent row and column permutation objective. Switch two edges of the four-dimensional cube as specified in [QuadraticTrap.lean](QuadraticTrap.lean). On this 4-regular graph the identity has zero cost. A different permutation $P$ has diagonal cost 16. If one side stays at $P$, every change of the other permutation raises the cost to at least 18. Symmetry applies the same conclusion to either side, so exact alternating assignment can stop at a wrong permutation.

## What information a local minimum can encode

The completely off-diagonal face can encode an arbitrary isomorphism decision. For two input graphs of equal order $n$, use the [complete-graph lift](CompleteLift.lean) to obtain connected regular graphs $F,H$ on $m=8n+14$ vertices, of the same degree $4n+6$. They are isomorphic exactly when the inputs are. Replace each vertex in each factor by its original vertex with an attached private path of length two. Write $F',H'$ for the resulting graphs. Their original vertices have degree at least three, their middle vertices have degree two, and their leaves have degree one. Thus decoration preserves and reflects isomorphism. Let $U=F'\sqcup H'$ and let $C$ be its simple complement. The matrix-search instance compares $C$ to itself on $6m=48n+84$ vertices and singles out the face of couplings supported entirely between the two factors.

Write $M=I+A_U$. It is invertible for every pair of base graphs. In the kernel, the leaf equation gives $z+y=0$ and the middle equation gives $y+x+z=0$, so the base vector $x=0$. The base equation $x+A_F x+y=0$ then gives $y=0$ and hence $z=0$; the same holds for $H$. This makes $E(X)=\|MX\|_F^2$ strictly convex.

For a doubly stochastic matrix commuting with $A_U$, write $d=A_U\mathbf1$. Then $Xd=d$. Moreover $X_{ij}>0$ implies $d_i=d_j$, since expanding $\sum_{ij}X_{ij}(d_i-d_j)^2$ using the row and column sums and $Xd=d$ gives zero. For any factor-to-factor block $Z$ intertwining $A_i,A_j$, it follows that
$$
A_i(Z\mathbf1)=Z d_j=\operatorname{diag}(d_i)Z\mathbf1.
$$
Block row sums therefore average their neighboring row sums, and connectedness makes them constant; likewise for column sums. As the orders agree, this gives the same decomposition $X=(1-t)S+tD$ into an off-diagonal and a diagonal feasible point whenever $0<t<1$. Regularity of the decorated graph is unnecessary. The off-diagonal face is nonempty: use $J/m$ between corresponding base layers, between corresponding middle layers, and between corresponding leaf layers in each direction. Equal base degrees and the two identity matchings along the paths verify commutation.

Let $a$ be the maximum of $E$ on the completely off-diagonal face. The face is a nonempty compact polytope, and $a>0$. As before, each maximizing point is isolated among its maximizers by strict convexity and finiteness of the vertices. Outside the face,
$$
E(X)\le (1-t)^2a+t^2\|M\|_F^2<a
\quad\text{for}\quad 0<t<\frac{2a}{a+\|M\|_F^2}.
$$
Thus each such point minimizes the quadratic error strictly locally in the entire doubly stochastic commutant of $C$. Its error is zero exactly when the original inputs are isomorphic. In one direction an off-diagonal perfect matching in a zero-error matrix gives a component-swapping isomorphism. In the other direction a factor isomorphism and its inverse give a zero-error off-diagonal permutation. The identity always has zero error elsewhere in the same polytope. Consequently deciding whether the *best* point on this specified face achieves the global minimum includes unrestricted GI. This does not give the maximizing point as part of the reduction. Lean verifies the support-restricted decision equivalence, including the commutation constraint, and the vertex count. It also verifies support preservation for a fixed vector and invertibility of the decorated shifted adjacency operator. The optimization and isolation argument is a paper proof. [Cross-face decision reduction](QuadraticCrossFace.lean) · [Support lemma](QuadraticSupport.lean) · [Path decoration](PendantPaths.lean)
