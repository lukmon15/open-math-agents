# Testing reduction to graphs with simple spectrum

Consider the strategy of adding a canonical low-rank perturbation to the adjacency matrix and then comparing graphs with simple spectrum. The following construction embeds every finite graph into a connected graph for which achieving simple spectrum requires a perturbation of rank linear in the number of vertices. It also preserves the automorphism group. The construction tests the rank requirement. An algorithm that recognizes the construction can remove the attached graph.

## The construction

For an input graph $G$ on $n$ vertices, set $t=n+2$. Start the auxiliary tree $T_t$ with a path on $t$ spine vertices. At each spine vertex attach two pendant paths, of lengths one and five. At the first spine vertex also attach a pendant path of length two. The tree has $7t+2$ vertices. Let $J(G)$ be the join of $G$ and $T_t$, adding every cross edge. Its order is $N=8n+16$. The adjacency matrix can be written in $O(N^2)$ entries.

**Recovery of the input.** Every input vertex has degree at least $7t+2$. Every tree vertex has degree at most $n+4$. These intervals are disjoint. The order of the output determines $n$, and the high-degree vertices induce $G$. Thus an isomorphism of outputs restricts to an isomorphism of inputs. Conversely an input isomorphism extends using the identity on the tree. The empty input is covered by the same construction.

**Rigidity of the auxiliary tree.** Its vertices of degree at least three are precisely the spine. They induce a path whose first endpoint has degree four in the tree and whose last has degree three. Any automorphism fixes both endpoints and then the entire spine. The pendant paths attached at each spine vertex have distinct lengths. Fixing their attachment vertex fixes each path pointwise. Consequently $J(G)$ has precisely the automorphisms inherited from $G$. In particular rigid inputs stay rigid.

**Connectivity.** For $n\ge1$, every vertex pair lies at distance at most two. Deleting fewer than $n$ vertices leaves a vertex in each factor, so the remaining graph is connected.

## A linear lower bound on perturbation rank

At each spine vertex $i$ define a vector $v_i$ supported on its two pendant paths. Give the short leaf value $-1$. Give the five vertices of the longer path values $1,0,-1,0,1$ in order away from the spine. All other entries, including all input vertices, are zero. The sum of the entries is zero.

The adjacency matrix acts by summing over neighbors. At the spine vertex the two nonzero contributions cancel. Along the long path each neighbor sum vanishes, including at both ends. Every input vertex receives the total sum on the tree, also zero. Thus $A_{J(G)}v_i=0$. The vectors have disjoint nonempty supports, so they are linearly independent. The nullity is at least $t=n+2$.

For any perturbation $D$ of rank $r$, restrict $D$ to the span of these vectors. Rank–nullity gives a subspace of dimension at least $t-r$ on which both matrices vanish. Hence $A_{J(G)}+D$ can have simple spectrum only if $r\ge t-1=n+1$. This includes diagonal perturbations on fewer than $n+1$ vertices. Likewise, attaching $k$ new vertices while retaining the old adjacency matrix imposes at most $k$ linear conditions on those vectors. At least $t-k$ independent zero modes extend by zero to the new vertices.

The Lean development verifies the vertex count, isomorphism equivalence for unequal as well as equal input orders, the length-two walk bound for nonempty inputs, and the perturbation bound over any characteristic-zero field. The rigidity, vertex-deletion connectivity bound, and new-vertex attachment arguments above are paper proofs. [Embedding](SpectralEmbedding.lean) · [Adjacency kernel](SpectralGadget.lean) · [Rank bound](SpectralNullity.lean)

## Forcing two repeated eigenvalues

A single repeated eigenvalue can be handled by matching the remaining simple eigenspaces. To test that stronger algorithm, complement $J(G)$ and apply the construction again, with one spine position for each vertex of $J(G)$ plus two. The second output has $64n+144$ vertices. Each join preserves and reflects isomorphism, as does taking complements.

The original $n+2$ zero modes sum to zero. On each of them the complement adjacency matrix acts as minus the identity, by the formula $A_{\rm comp}=\mathbf{1}\mathbf{1}^T-I-A$. Extending by zero across the outer join preserves those modes at eigenvalue $-1$. The outer tree supplies another $8n+18$ independent modes at eigenvalue zero. A perturbation of rank at most $n$ leaves dimensions at least two in both eigenspaces. This precludes a uniform sublinear-rank perturbation to the class with at most one repeated eigenvalue, even after restricting to these connected outputs.

[Two-stage embedding](SpectralDoubleEmbedding.lean) · [Complement eigenspaces](SpectralComplement.lean) · [Both dimensions after perturbation](SpectralObstruction.lean)

## The remaining algorithmic question

This family prevents a sublinear-rank repair from working uniformly, including on rigid inputs. A full-rank equivariant perturbation is still conceivable. Assigning every vertex a distinct equivariant weight already supplies a canonical order on rigid graphs. A method which uses repeated weights would need to prove that its residual eigenspaces can be matched in polynomial time on every input.

For comparison, when all but at most one distinct eigenvalue are simple, the sign ambiguity has a direct description. Group the rows of the normalized simple eigenvectors by their vectors of absolute coordinate values. On the nonzero coordinates of each group, record each row as a Boolean sign pattern. The shifts sending one such multiset to the corresponding multiset in the other graph form either the empty set or a translate of its stabilizer in a binary vector space. To find these shifts, fix one source row and try each target row in its group. Synchronizing the resulting constraints across groups amounts to solving a binary linear system. Any remaining single eigenspace has projector equal to the identity minus the sum of the simple projectors. Multiple repeated eigenspaces introduce separate orthogonal transformations, for which the sign argument gives no general decision method.

[Classical bounded-eigenvalue-multiplicity algorithm](https://logic.pdmi.ras.ru/~grigorev/pub/eigen.pdf)
