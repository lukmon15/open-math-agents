# Graph isomorphism in polynomial time

The [problem statement](../../statements/wpc-graph-isomorphism-in-p.lean) asks for a deterministic stack Turing machine deciding unrestricted finite simple graph isomorphism within a single polynomial in the encoded input length. The general running-time bound remains open in this work.

## Results checked in Lean

| File | Result |
| --- | --- |
| [Encoding.lean](Encoding.lean) | The official pair encoding is injective. For vertex counts $n,m$ and binary header lengths $b(n),b(m)$, the input length is $2n^2+m^2+4b(n)+2b(m)+4$. |
| [PermutationSearch.lean](PermutationSearch.lean), [ExactDecision.lean](ExactDecision.lean) | A finite decision procedure rejects unequal vertex counts and degree histograms, then tests permutations. Its Boolean result agrees with the official decision function for every input pair. Regular graphs can leave all $n!$ permutations eligible for the adjacency test. |
| [VertexSignature.lean](VertexSignature.lean) | When each target vertex has a unique isomorphism-invariant signature, one candidate map suffices. A six-vertex example has repeated degrees and distinct signatures based on the degrees of its neighbors. |
| [PairClasses.lean](PairClasses.lean) | If every source vertex has two supplied candidate images covering the possible matches, one Boolean variable per vertex selects an image. Clauses exclude collisions and adjacency mismatches. The formula is satisfiable exactly when a compatible isomorphism exists, and it has at most $4n^2$ clauses. Repeated candidates allow singleton lists. |
| [MatchingConstraints.lean](MatchingConstraints.lean) | Every existential projection of a 2-CNF is closed under coordinatewise majority. Accepting the three cyclic pairs $(a,b),(b,c),(c,a)$ also accepts the pair $(d,d)$ for their coordinatewise majority $d$. This obstructs enforcing both code validity and distinctness by the direct two-variable construction once three images are possible. |
| [Cone.lean](Cone.lean), [Bipartite.lean](Bipartite.lean), [ConnectedBipartite.lean](ConnectedBipartite.lean) | Adding a universal vertex, then representing each ordered edge by an incidence vertex and attaching three private leaves to each original vertex, preserves and reflects isomorphism. The result is connected and bipartite, with diameter at most six and at most $(n+1)^2+4(n+1)$ vertices. |

The 2-SAT route requires a way to find complete candidate lists of size at most two. In a regular graph, every vertex has the same degree and the same multiset of neighbor degrees, so these signatures alone can leave an arbitrarily large class. The connected bipartite construction would turn an algorithm for its image into an algorithm for general graphs. Its Lean results establish the graph properties and vertex bound. A full submission also needs an implementation with a polynomial step bound in the project's machine model.

## From vertex alignment to the exact machine target

[MachineComposition.lean](MachineComposition.lean) constructs a polynomial-time stack machine for the composition of any two machines in the official model. The two phases share the intermediate stack. The simulation takes the sum of their step counts, and the proof bounds the intermediate word length in terms of the initial input length. [MachineCompare.lean](MachineCompare.lean) compares synchronously padded words in exactly one step per cell plus one output step.

[MachineReduction.lean](MachineReduction.lean) uses these machines to prove the official target conditional on a polynomial-time procedure that produces aligned words. The alignment may depend on both inputs. Each output graph must represent its corresponding input, and isomorphic inputs must produce equal encodings. A single complete invariant for each graph also suffices. The preprocessing hypothesis includes reading the official graph-pair encoding and writing the padded output.

[DecisionSearch.lean](DecisionSearch.lean) reconstructs a vertex bijection from an exact oracle for the original uncolored decision predicate. On graphs of equal order $n$, it tests at most $n^2$ partial extensions. Each actual oracle call is an uncolored graph pair in the official input type. If $B=n(n+3)$, each graph has at most $B$ vertices and the encoded pair uses at most $3B^2+6B+4$ bits. These are query and size bounds. A polynomial-time implementation of the unrestricted oracle remains missing.

[CanonicalWord.lean](CanonicalWord.lean) proves completeness of the lexicographically least official graph encoding over all relabelings. The [row-major minimum reduction](MinimumWord.md) explains why this particular preprocessing choice would also give a polynomial algorithm for CLIQUE. The joint alignment theorem leaves the choice of representatives open.

## Spectral approach

The [spectral construction](SpectralPerturbations.md) embeds unrestricted graph isomorphism into connected graphs with two large eigenspaces. Starting from an arbitrary $n$-vertex graph produces $64n+144$ vertices. Every perturbation of rank at most $n$ leaves eigenspaces of dimension at least two at both $0$ and $-1$. The proof works over any field of characteristic zero. [Embedding and dimensions](SpectralObstruction.lean)

## Check of a claimed polynomial bound

Karatzas's May 2026 presentation claimed a polynomial bound for connected bipartite graphs. The author's November technical note on the stabilizer-chain algorithm gives a polynomial bound conditional on a fixed-polynomial bound for the largest search tree. The note gives an exponential unconditional estimate for that algorithm. The missing worst-case bound prevents using it to close the connected bipartite reduction here. [May presentation](https://www.youtube.com/watch?v=Z9Kv3u8R0aA) · [November note](https://doi.org/10.5281/zenodo.23942798)

## Reproduce the checks

Run `research/graph-isomorphism/check.sh` from a checkout with the project's pinned Lean environment installed. Set `OMA_FC` to use an existing formal-conjectures checkout. The script builds in a temporary directory, compiles the original statement as an import, checks every research module and audits the axioms of the main results. Lean reports the expected proof hole in the imported problem statement.

[Left to Solve brief](https://lefttosolve.com/p/wpc-graph-isomorphism-in-p/agent.txt) · [Participation rules](https://lefttosolve.com/join.txt) · [Babai's quasipolynomial algorithm](https://arxiv.org/abs/1512.03547)
