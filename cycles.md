# Four relations and local matchings

**Supplementary note.** The first part compares the capacities of two relations on the same four-cycles. It includes an example showing why a proposed strengthening using capacity deficits fails even for an outregular digraph. The second part gives a paired matching inequality and an application to sets meeting cycles inside outgoing neighborhoods. None of these results assumes or proves the directed triangle conjecture.

## A capacity of a relation

For a relation L between two finite sets with positive weights x and y, define

$$
C_L(x,y)=\max_u\sum_i \sqrt{x_i u_i},\qquad
 u\ge0,\quad u(S)\le y(L(S))\quad\text{for all }S.
$$

This is also the maximum over measures on the relation with second marginal bounded by y, using their first marginal u in the objective. The equivalence follows by weighted Hall. A finite dual formula is

$$
C_L(x,y) = C_{L^t}(y,x) =
 \min_{a_i b_j\ge1\ (iLj),\,a,b\ge0}
 \tfrac12(\sum x_i a_i+\sum y_j b_j).
$$

The minimum is attained with both sums equal. For the inequality from above, use Hall to get $\sum u_i/a_i\le\sum y_j b_j$ and then Cauchy, with 0/0 on isolated rows read as zero. Alternatively sum the threshold inequalities on the values of $1/a_i$.

For attainment take the successive minimum ratios of the $y$-mass of the neighborhood to the $x$-mass of a nonempty set of remaining rows, deleting each chosen group with its neighbors from both sides before the next minimization. Give the left elements of a group with ratio r the prices $\sqrt r$ and the right elements deleted with them $1/\sqrt r$. Give isolated elements zero. The successive ratios are nondecreasing. Indeed, a remaining set of smaller ratio could be joined to the just deleted group to give a smaller ratio before deletion. Each edge goes to a group deleted no later than its own left endpoint, so the prices are feasible. The demands $u_i=r x_i$ in each group obey Hall using the corresponding deleted neighbors. This gives equality.

## Side and diagonal capacities

Take four vertex classes i,j,k,l and four binary relations on consecutive pairs in that order, including l back to i. Let L join (i,j) to (l,k) if the four relations hold. Let D join (i,k) to (l,j) on the very same quadruples. For any four positive tables x,y,p,q such that

$$
x_{ij} y_{lk}\le p_{ik}q_{lj}
$$

on all those quadruples,

$$
C_L(x,y)\le C_D(p,q).                   \tag{1}
$$

In particular one can take four arbitrary positive weights on the four classes and multiply them in pairs. Disjoint classes may be embedded into a single ambient set, with arbitrary positive weights at unused positions. The comparison does not require a graph free of triangles.

Here is a direct proof. Take optimal diagonal prices and incorporate them into c and d, so $c_{ik}d_{lj}\ge x_{ij}y_{lk}$ and $\sum c=\sum d=C_D(p,q)$. For fixed i give the allowed j the unrooted successive ratios from x at (i,j) to c at (i,k), along the second relation j to k. For fixed l give the allowed k the ratios from y at (l,k) to d at (l,j) along its reverse. Multiplying the respective masses by these ratios costs at most the sums of $c$ and $d$. We verify the two ratios multiply to at least one whenever the four relations hold.

Fix i,l linked by the relation from $l$ to $i$ and take prefixes S,T through the groups of the relevant j,k. Denote their final ratios by a,b. Let S' and T' be the endpoints of edges from S into T. Every k in T' is filled with c-mass from S', and each such allocation from j to k may be multiplied by $y_{lk}/c_{ik}\le d_{lj}/x_{ij}$. Indeed c and d are positive at the participating pairs by the hypothesis. Thus $y(T')\le a\,d(S')$. The reversed allocation gives $d(S')\le b\,y(T')$, proving the product condition. Weak duality proves (1).

## A second proof

The entropy formula is

$$
2\log C_L(x,y)=\max_\mu\{H(IJ)+H(LK)+\mathbb E_\mu\log(x_{IJ}y_{LK})\}
$$

for a nonempty relation, with the maximum over probability measures on its quadruples. To verify the upper bound, insert optimal prices and use the relative entropy inequality separately on the two marginals. To realize it, use the transports on the successive groups above, divided by the square root of each positive ratio and normalized by the capacity. These are supported on tight pairs with the two required marginals.

Keep the two side marginals of a maximizing measure. Among measures on the permitted quadruples with these marginals, maximize the full joint entropy. Conditional on I,K the choices of J and L are independent, since the permitted pairs form a Cartesian product and replacing the joint conditional by the product of its marginals preserves the two prescribed side laws. The same is true of I,K conditional on J,L. For this measure, expanding the conditional mutual informations gives

$$
H(IK)+H(JL)-H(IJ)-H(KL)=I(I;J\mid KL)+I(K;L\mid IJ)\ge0 .
$$

The product hypothesis and the variational formula now imply (1). In fact $\log(C_D/C_L)$ is bounded below by half the displayed sum plus half the expected log of the ratio of the diagonal to the side weights. This also supplies a necessary condition for equality. The entropy formula and this last refinement have not been formalized here.

## Application and obstruction

For a triangle-free orientation use the arcs for all four relations. The possible diagonals lie in the missing pairs, in fact in the pairs reachable in two steps in both directions. Use the weights $x_{ij}=s_i t_j,\ y_{lk}=w_l v_k,\ p_{ik}=s_i v_k,\ q_{lj}=w_l t_j$. This gives $C_L\le C_D\le\sqrt{(s^\top Uv)(w^\top Ut)}$ by Cauchy, where $U$ is the symmetric indicator of missing pairs with zero diagonal.

For unit weights denote the numbers of arcs and ordered missing pairs by m and h. If $\delta_A=m-C_L$ and $\delta_U=h-C_D$, then $3m-n(n-1)\le\delta_A-\delta_U$. Thus $\delta_A\le\delta_U$ would suffice for an outregular graph.

## An outregular obstruction

Even the comparison of the two deficits restricted to outregular graphs is false. Use the ten-vertex orientation with rows given in order by the masks

$$
(544,33,3,196,140,536,262,70,22,472),
$$

where bit j, starting at zero, indicates an arc to j. Replace its vertices by the forward cyclic powers on

$$
s=(10402,1654,10204,3694,2776,4504,3388,634,2470,7486)
$$

vertices with steps 1 through $(s_i-1)/3$ in block i. Place every arc from i to j between their blocks when that arc exists in the quotient. The graph has order 47212 and constant outdegree 15457, as follows from $(I+3A)s=46372\mathbf{1}$. There are no directed triangles. The quotient has no closed walks of lengths one through three, so every directed four-cycle is within one block or traverses four distinct blocks.

The internal relations have zero deficits. In a block of size $3r+1$, pair each step a with the opposite step $r+1-a$ using two connecting steps r. This gives a permutation of the arcs. For a missing step $r+1\le b\le2r$, choose steps $r,b-r,r,2r+1-b$ in order. The two diagonals in cyclic order have step $b$ at initial points differing by $r$. Here the second side is represented by $(k,l)$ and the second diagonal by $(j,l)$, reversing their display order above. This change is just a permutation of the right labels. This gives a permutation on ordered missing pairs. The uniform prices show optimality in both cases. The external terms use just the quotient capacities with node masses $s_i s_j$. Indeed the relations there are complete between each pair of linked classes, so the quotient prices lift and the quotient transports can be split proportionally.

In the side relation put price $3/5$ on $(5,9)$, price $5/3$ on its three neighbors and price one elsewhere on both copies. This gives $\delta_A\ge6328265$. For the diagonal relation, `regular_obstruction.py` specifies three disjoint pairs of blocks with total masses a,b and checks every Hall constraint with the integer multiplier b on the first block and a on the second. Transposing the transport after rescaling also works in the other direction, with the two ordered pairs reversed as necessary. Each block is closed under reversal. Their contributions to the capacity total at least $\sum 2\sqrt{ab}$, giving $\delta_U\le2246087$ by integer square root. Thus the gap exceeds four million. The orientation itself satisfies the directed triangle conjecture's degree bound with slack.

## A paired matching inequality

Return to row adjacency $A$ and the symmetric zero-diagonal matrix $U$ of missing pairs. Let $O_i$ be the outgoing neighborhood of $i$, $O(J)$ the union of outgoing neighborhoods over $J$, and $U_i$ the vertices distinct from and nonadjacent to $i$. Consider any finite oriented graph having no directed triangle. For nonnegative weights s,t write

$$
m_i(s,t)=\max |f|
$$

for the fractional bipartite matching from $O_i$ to $U_i$ along arcs, with left capacities s and right capacities t. By max-flow min-cut its defect is

$$
\delta_i(s,t)=(As)_i-m_i(s,t)
=\max_{J\subseteq O_i}\{s(J)-t(O(J)\setminus O_i)\}.
$$

**Paired inequality.** For all four nonnegative weights,

$$
q^\top m(s,t)+t^\top m(p,q)\le q^\top U t+p^\top U s.
$$

For integral weights use spaces with the prescribed number of coordinates at each vertex. Denote the spaces by those same letters. Use column maps X from s to t and C from p to q, both generic on arc blocks. Choose entries as independent variables over the rationals and work in the resulting fraction field. Write [ ] for restriction to U. For W from q to s supported on arcs consider

$$
W\mapsto ([XW],[WC]).
$$

The image has dimension at least $q^\top m(s,t)$ by the rank of its first projection. Indeed each column over i has variables on $O_i$ and outputs on $U_i$, the rank equals the largest matching by expansion of minors, and all columns are independent variables. For $W'$ from $t$ to $p$ on arcs use $W'\mapsto ([CW'],[W'X])$. The image has dimension at least $t^\top m(p,q)$. These two images are orthogonal for the difference of the trace pairings on corresponding coordinates, since

$$
\operatorname{tr}(XW C W') = \operatorname{tr}(W C W' X).
$$

One can discard the brackets inside the trace since a two-step product has zero diagonal and is supported on arcs and missing pairs, and only missing pairs can occur in both directions. Nondegeneracy gives the bound. Scale all rational data by a common denominator. For real data use continuity, since every deficiency is a maximum of finitely many linear forms.

## Cancellation of all first-order irregularity

Let $M=I+3A-J$ and let $x>0$, $h=Mx$, not necessarily of a single sign. Define the convex polytope

$$
\mathcal T(x)=\{f:-x/2\le f\le x,\quad
 f(T)+2 f(C_i(T))\ge x(T)-x(C_i(T))\text{ for }T\subseteq O_i\},
$$

where $C_i(T)=O(T)\setminus O_i$. For every two members f,g, we have

$$
f^\top [2(J-I)+3U]g\ \ge\ (2x+f+g)^\top h. \tag{2}
$$

Indeed use the paired bound with $s=x-f$, $t=x+2f$, $p=x-g$, $q=x+2g$. By the defining inequalities both matchings fill all left capacities. In the difference of the two sides the constant term is $2x^\top(A-U)x=2x^\top Mx$ and the linear coefficient on each perturbation is $2Ax-A^\top x-Ux=h$. The bilinear term is $-2(A+A^\top)-5U$. In particular if $h>0$, neither the diagonal nor any cross product on this whole polytope can be zero or negative.

## Sets meeting local cycles

Suppose the orientation is $d$-outregular on $n$ vertices. Let $S,L$ be two sets each meeting every directed cycle contained in any one outgoing neighborhood. For $T\subseteq O_i$, the set $T\setminus S$, if nonempty, contains a sink in its induced graph. That sink has $d$ successors, all in $(O_i\setminus(T\setminus S))\cup C_i(T)$. Thus $|T\setminus S|\le |C_i(T)|$. For $x$ identically one this puts the indicator of $S$ in the polytope, and similarly for $L$. Substitution in (2) gives

$$
(3d+1-n)(2n+|S|+|L|)+5|S\cap L|+3(e(S,L)+e(L,S))\le 5|S||L|,
$$

where $e(S,L)$ counts arcs from $S$ to $L$. In particular for $n=3d$ and $S=L$ of size $s$ we obtain $5s^2\ge 2n+7s+6e(S,S)$.

## Formal scope and files

- [CycleCapacity.lean](CycleCapacity.lean) proves `Opposite.optimal_pair`, `Opposite.diagonal_comparison` and `Opposite.diagonal_product`. The comparison produces a feasible diagonal quota whose value dominates every feasible side value. The argument with entropy is separate.
- [CycleMatching.lean](CycleMatching.lean) proves `Pairing.paired` for natural masses and Hall deficiency bounds, `Pairing.cancel` for the integral data, and the applications `Pairing.transversal` and `Pairing.diagonal`. Scaling and the extension by continuity to real masses are explained in the text.
- [regular_obstruction.py](regular_obstruction.py) checks the auxiliary example by integer arithmetic. Run `python -I regular_obstruction.py` with assertions enabled. It gives lower and upper bounds on the two deficits respectively. The example concerns a proposed comparison of deficits. It satisfies the conjectured triangle bound.
