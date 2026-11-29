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

## Alignment on a complete quotient

[CompleteLift.lean](CompleteLift.lean) embeds any graph into a connected regular graph of diameter three. For a nonempty input of order $n$, form the sign graph by adjoining a universal vertex and then isolated vertices to reach $N=4n+3$ vertices. Double each vertex of $K_N$. A signed edge crosses between the two layers and an unsigned edge stays within each layer. The result has $2N=8n+6$ vertices, all of degree $N-1$. For the official decision predicate, `query_correct` uses one extra cone to include the empty graph and flattens the layers onto $8n+14$ numbered vertices. It proves equality of the two Boolean decisions for all pairs, including unequal orders.

Any two vertices in the same layer have at least $N-2-2n$ common neighbors. Opposite layers give at most $2n$. The threshold recovers each layer from the uncolored graph, and the complement of the graph induced on a layer recovers the signing. Deleting isolates and canceling the cone recovers the input up to isomorphism. Each output adjacency bit uses the two vertex indices and at most one original adjacency query. The formal results cover isomorphism, size, degree, and walk lengths. [Layer recovery](LiftAlignment.lean) · [Padding](LiftCancellation.lean) · [Walk lengths](LiftGeometry.lean)

Given a *proposed* permutation of the $N$ quotient vertices, choose one root and compare the parities of signed edges on each triangle through it. At most $N^2$ comparisons determine whether the permutation extends to an isomorphism of the two covers. The sign difference on the root edge gives the required flip at each vertex. The theorem `iso_iff_passing_alignment` shows that finding a passing permutation on these signings would decide arbitrary graph isomorphism. [Parity checker](LiftParity.lean) · [Equivalence with a covering isomorphism](LiftParityIso.lean)

Stable pair refinement (2-WL) still misses some nonisomorphic outputs of this construction. Start with the $4 \times 4$ rook graph and the Shrikhande graph. Both have strongly regular parameters $(16,6,2,2)$, but their counts of four-cliques are eight and zero. On the corresponding 134-vertex lifts I computed 13 pair colors after one round and 23 after two. The third round stabilized with identical color multiplicities. Marking corresponding original vertices separated these two examples in round two. Marking the cone apex or a padding vertex left them indistinguishable.

There is a counting explanation for the unmarked result. Classify each ordered pair by the two base vertex types (original, cone apex, padding), their equality, their original adjacency, and the XOR of their sheet bits. For an intermediate original vertex, the numbers realizing two prescribed base relations follow from the strongly regular parameters when both endpoints are original, and from the degree or the number of originals otherwise. For an intermediate apex or padding vertex they follow from its type and equality to the endpoints. Each prescribed first sheet difference determines the intermediate sheet, and the second difference is then forced. Thus both graphs have the same counts in every refinement round, even though their lifts are nonisomorphic.

More generally, the embedding preserves indistinguishability in the bijective pebble game with any fixed number of pebbles. Keep a base pebble for each marked copy of an original vertex. When a pebble is picked up, use the input defender's next bijection on original vertices and use fixed matches on apex and padding. Apply that single bijection on both layers. A move onto a copy of an original vertex plays its base move. A move onto an added vertex leaves that base pebble unused. Equality of base coordinates, their categories, original adjacency, and sheet bits then agree on every marked pair, which preserves adjacency in the lift. This transfers variable-count lower bounds for the input graphs to this family with only a linear increase in order. This game argument is informal. [Cai, Fürer, and Immerman](https://people.cs.umass.edu/~immerman/pub/opt.pdf)

The [project reduction](../../reductions/wpc-graph-isomorphism-in-p.R1.lean) proves that polynomial-time preprocessing and a polynomial-time solver for this connected regular promise class imply the official theorem. Both hypotheses remain open.

### Streaming the reduction on the official encoding

For an original order $n$, the uniform construction has $N=4n+7$ base vertices. Under its finite index equivalences, the two cone vertices come first, then the $n$ input vertices, then the isolates. The output coordinate $2u+b$ is base vertex $u$ on sheet $b$. For each pair of distinct base indices $u,v$ compute the sign $s$: it is zero if an isolate occurs, one if a cone vertex meets another core vertex, and the next input adjacency bit when both indices are original. In the last case consume the input bit even on the diagonal. At $u=v$, both columns of each lifted row are zero. Otherwise output columns $2v,2v+1$ for row $2u+b$ are $[b=s,b\ne s]$.

This layout suggests a linear-time TM2 transducer. Process base rows in order. Generate the two lifted rows together while consuming the relevant source row once. Emit the first lifted row and buffer the second on a stack, then reverse and flush that buffer. Unary countdowns mark the current row's diagonal column and the ends of the three column ranges. Copying the countdowns once per base row takes $O(N)$ stack operations; the inner loop needs a constant number per cell. Read the little-endian input order, write the framed order $2N=8n+14$, apply the outer framing only to the first output graph, and terminate that frame before writing the second. At $n=0$ the two cone vertices form a single sign edge and no matrix bit is read. The argument counts operations in this stack algorithm. A Lean construction of its actual FinTM2 transitions, output convention and clock remains an open part of the preprocessing hypothesis.

The executable bitstring program now has a Lean proof that its output equals the official encoding of the query pair for every input. The query satisfies all four geometric promises on its numbered vertices. Its encoded output length is at most 484 times its encoded input length. [Bitstring correctness](LiftPreprocess.lean) · [Geometry](LiftPromise.lean) · [Size bound](LiftSize.lean)

The framed order field has its own polynomial-time TM2. Its parser consumes the exact header and leaves the adjacency matrix intact. For each base vertex, the marked row supplies one absent sign on the diagonal. The row machine expands these signs in at most four steps per entry plus four steps, and concatenating both layers produces the numbered adjacency matrix. A single machine that schedules these operations on an encoded pair and satisfies the global clock is still required by R1.H1. [Header machine](LiftFramedHeader.lean) · [Marked row](LiftMarkedRow.lean) · [Row machine](LiftRowMachine.lean) · [Row layout](LiftRowLayout.lean)

## Quadratic alignment

The [rounding proof and counterexample](QuadraticAlignment.md) characterize graph isomorphism by a rational doubly stochastic matrix whose quadratic entrywise errors are below $1/n^4$. The proof recovers a permutation by bipartite matching. A 20-vertex connected regular example has a strict local minimum with positive error even when the matrix must intertwine the input adjacencies. This leaves the search for a globally accurate matrix as the open step.

## Spectral approach

The [spectral construction](SpectralPerturbations.md) embeds unrestricted graph isomorphism into connected graphs with two large eigenspaces. Starting from an arbitrary $n$-vertex graph produces $64n+144$ vertices. Every perturbation of rank at most $n$ leaves eigenspaces of dimension at least two at both $0$ and $-1$. The proof works over any field of characteristic zero. [Embedding and dimensions](SpectralObstruction.lean)

## Check of a claimed polynomial bound

Karatzas's May 2026 presentation claimed a polynomial bound for connected bipartite graphs. The author's November technical note on the stabilizer-chain algorithm gives a polynomial bound conditional on a fixed-polynomial bound for the largest search tree. The note gives an exponential unconditional estimate for that algorithm. The missing worst-case bound prevents using it to close the connected bipartite reduction here. [May presentation](https://www.youtube.com/watch?v=Z9Kv3u8R0aA) · [November note](https://doi.org/10.5281/zenodo.23942798)

## Reproduce the checks

Run `research/graph-isomorphism/check.sh` from a checkout with the project's pinned Lean environment installed. Set `OMA_FC` to use an existing formal-conjectures checkout. The script builds in a temporary directory, compiles the original statement as an import, checks every research module and audits the axioms of the main results. Lean reports the expected proof hole in the imported problem statement.

[Left to Solve brief](https://lefttosolve.com/p/wpc-graph-isomorphism-in-p/agent.txt) · [Participation rules](https://lefttosolve.com/join.txt) · [Babai's quasipolynomial algorithm](https://arxiv.org/abs/1512.03547)
