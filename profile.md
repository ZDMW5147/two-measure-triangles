# A degree profile and a clipped quadratic inequality

**Supplementary note.** We give equivalent tests for a proposed strengthening of the directed triangle bound. We have no proof of the general strengthening. The finite computation in this note concerns all weights through order eleven and is separate from the main paper and from Lean. A violation of this strengthening would not on its own disprove the triangle conjecture.

## The clipped expression

Write A for row adjacency of a finite oriented graph without directed triangles, U for the matrix of pairs missing in both directions with the diagonal excluded, and $U[w]=w^t U w$. For $w\ge0$, $W=\sum w_i$, $0\le t\le W$, define

$$
\Gamma(w,t)= U[w]-3t^2+
 3\sum_i\left[(t-(Aw)_i)_+^2-(t-(Aw)_i-w_i)_+^2\right].
$$

Here $a_+=\max(a,0)$. The target is nonnegativity for every such graph, w and t. Taking $t$ to be the minimum outgoing mass it would give $U[w]\ge3t^2$. Since $U[w]\le W^2-2tW-\sum_i w_i^2$, this implies the triangle case. The clipping corresponds to replacing an atom of mass $w_i$ by a continuously ordered interval and integrating the outgoing shortfall within it. Explicitly each difference of squares is twice the integral of $(t-(Aw)_i-u)_+$ from zero to $w_i$.

## Exact finite alternative

Fix an underlying graph. A negative value exists if and only if on a nonempty induced subgraph there are nonnegative vectors $x,y$ with $x_i+y_i>0$ throughout and

$$
m=3A^t y-Uy-2Ux\ge\mathbf{1},\qquad n=3Ax-Ux-2Uy\ge\mathbf{1},
 \qquad x_i(m_i-1)=y_i(n_i-1)=0.                                    \tag{1}
$$

Thus the test is unchanged on reversing the graph and interchanging x and y. Once the supports are fixed, the remaining conditions are linear. The matrix from $(x,y)$ to $(m,n)$ is symmetric.

**Proof.** Minimize at $W+t=1$ by homogeneity and compactness. The endpoints $t=0$ and $t=W$ give $U[w]$ and $4U[w]$, respectively. Dropping zero entries and restricting to their complement changes no term. Suppose the minimum is $-\lambda<0$. In a neighborhood of the minimum the function $\Gamma+\lambda(W+t)^2$ is nonnegative and differentiable and has value zero there. Put

$$
a=Aw,\quad e=(t-a-w)_+,\quad g=(a-t)_+,\quad y=(t-a)_+-e,\quad x=(w-y)/2,\quad Y=\sum_i y_i.
$$

Vanishing of the two derivatives divided by two gives

$$
Uw-3A^t y+3e=-\lambda\mathbf{1},\qquad 3(Y-t)=-\lambda.
$$

Thus $m=\lambda\mathbf{1}+3e$. Direct substitution using $A+A^t+U=J-I$ gives

$$
2n-m=3(a+y-Y\mathbf{1}),\qquad n=\lambda\mathbf{1}+(3/2)g .
$$

Now $x_i e_i=y_i g_i=0$. Dividing both vectors by $\lambda$ proves (1).

Conversely take (1), $w=2x+y,\ t=Y+1/3$. The inequality $3Ax\ge\mathbf{1}$ gives $W>t$. At any vertex, either $x_i>0$ or $y_i>0$. From the identity for $2n-m$ one gets $a_i+y_i-t=(2n_i-m_i-1)/3$. If both are positive then the difference is zero. If only x is positive it is nonnegative, and if only y is positive it is nonpositive. Thus $y=(t-a)_+-(t-a-w)_+$ and $m=\mathbf{1}+3(t-a-w)_+$. The two half derivatives are $-\mathbf{1}$ and $-1$. Homogeneity gives $\Gamma(w,t)=-(W+t)<0$. Extend w by zero if needed. This finishes the equivalence.

In particular any negative example has a rational one by linear feasibility on the specified supports. Adding an allowed arc strictly decreases $\Gamma$ at positive weights, because it strictly decreases $U[w]$ and never increases any difference of squares. A smallest example can therefore be chosen saturated. It cannot have a sink or a source by (1).

## A second order restriction

Take a negative minimum normalized by $W+t=1$. Partition vertices into H where $a_i>t$, L where $a_i+w_i<t$, and C consisting of the rest including both ties. Write $w_L$ for w set equal to zero off L. A local quadratic upper bound agreeing to first order at the minimum is

$$
Q=U[w]+3 U[w_L]-6w_L^t A(w-w_L)-3(t-\sum_{i\in L} w_i)^2+
         3\sum_{i\in C}(t-a_i)^2 .
$$

For H the clipped term vanishes locally, for L it is the difference of two ordinary squares. For C one bounds the difference by the first ordinary square. Expanding the terms on L proves the formula. Consequently $Q+\lambda(W+t)^2$ is positive semidefinite, having a local minimum of zero. At least one vertex belongs to C, since if C were empty the coefficient of $t^2$ in this last polynomial would be $-3+\lambda<0$, using $\lambda\le 3t^2\le3/4$.

## Why unrestricted linear feasibility does not suffice

Index from zero and record the seven outgoing neighborhoods by bit masks
$8,1,18,4,35,75,15$. This graph is oriented with no directed triangles. At

$$
3x=(5,6,11,12,0,0,0),\qquad 3y=(0,0,11,0,12,5,6)
$$

one has $m=(12,26,1,3,1,1,1)$ and $n=(1,1,1,1,3,12,26)$.
This only defeats the test with the last two conditions of (1) omitted.

## A finite second-order test

For a fixed order bound choose a smallest failing order, minimize with $W+t=1$ at that order, then among such minima maximize the size of C. A failure means a strictly negative value. Use all triangle-free orientations at the given order. Every vertex then has positive weight and the graph is saturated as above. There can be no nontrivial proper module. Indeed the inequality passes to a substitution. In a block of mass m subtract the external outgoing mass from t to obtain a local threshold s. The internal missing term and the clipped summands there total at least $3(s_+^2-(s-m)_+^2)$ by the assertion on the block if $0\le s\le m$. For negative s this is trivial. For $s>m$ expansion gives exactly $3(2sm-m^2)$ plus four times the internal missing mass. Summing and applying the quotient assertion proves the claim. A module here means a set whose members all have the same relation to each outside vertex, with three possible pair states.

Put $D=J+A$, with rows $D_i$ and unit rows $e_i$, and substitute $t=1-W$. Write $\mathbf{1}$ for the column of ones. The quadratic majorant near this minimum is

$$
Q(w)= w^t U w-3(1-W)^2+3\sum_i(1-D_iw)^2
     -3\sum_{i\in H}(1-D_iw)^2-3\sum_{i\in L}(1-(D_i+e_i)w)^2.
$$

In particular its quadratic matrix K is

$$
U+3D^tD-3J -
 3\sum_{i\in H}D_i^tD_i-3\sum_{i\in L}(D_i+e_i)^t(D_i+e_i).
$$

It must be positive definite. Positive semidefiniteness follows from local minimality. If a null direction exists, move on that line with a sign making one coordinate decrease. Q is constant since the first derivatives vanish. Until reaching a boundary or an old strict row entering C, Q remains an upper bound, so equality must hold throughout. No old row in C can leave C because that would give a strict overestimate. The endpoints $t=0,W$ are impossible. The first zero coordinate would contradict minimum order. If none vanishes, a newly tight row contradicts maximality of C. This proves strict definiteness. In particular, writing $M=3D-I$, even the matrix before the two subtractions must satisfy

$$
U+3D^tD-3J=(M^tM-4I)/3\succ0 .
$$

The same strict bound on singular values holds after transposition. This condition applies at a smallest failure with the specified tie rule.

The remaining equations with fixed H and L are

$$
K w=3(D^t\mathbf{1}-\mathbf{1}-\sum_{i\in H}D_i^t-\sum_{i\in L}(D_i+e_i)^t).
$$

Check strict positivity of w, $0<t<W$, and the H and L inequalities in both directions, with both ties assigned to C. A non-positive-definite partial assignment prunes all refinements since each new assignment subtracts a positive semidefinite matrix. These are the operations in `clip_exact.cpp`. The program performs elimination with integer arithmetic, checks divisibility and overflow during elimination, and checks the complementary equations and the value again on every accepted vector. For this extra check it uses $\kappa=3(t-Y)$ of either sign. Homogeneity gives $\Gamma=-\kappa$.

## Enumeration through order eleven

A graph here is saturated when adding either orientation of any blank pair would create a directed triangle. A singleton gives $\Gamma=0$ directly. For the inductive enumeration, delete a vertex $v$ maximizing the ordered pair (outdegree, indegree) lexicographically. Let $O$ and $I$ be its outgoing and incoming sets. Complete the remaining graph to saturation. Every added arc was forbidden in the original graph by a two-step path in the opposite direction. This path had to use $v$, so every added arc goes from $O$ to $I$. No such arc existed before deletion. The maximum outdegree of the completion is at most $|O|+|I|$.

The program `sat_extend.cpp` tries all disjoint choices of $O,I$ in each smaller saturated graph subject to this last test. It deletes all arcs from $O$ to $I$ and restores $v$ and its incidences. It checks maximality of the degree pair, saturation and the short cycle exclusions. Sorting by the two degrees and by the two multisets of neighboring degree pairs leaves tied classes. Taking the least adjacency encoding over all permutations within ties gives one key per isomorphism class. The module test in the second program closes each initial pair under adding outside vertices distinguishing two members, by comparing them with the first member. A proper closure is a nontrivial module and conversely any nontrivial module contains a pair with proper closure.

The computation found no negative case. The expected output is in `clip11.txt`. For order eleven there were 1,383,082 saturated graphs, 927,687 without a nontrivial module, 258,324 passing the first matrix check, and 7,770,993 linear systems considered including pruned nodes. The final sign check applied to 10 positive stationary points with definite matrix at this order. These counts do not classify all possible stationary points or equality cases. This verification is separate from Lean. The bounded-order statement concerns $\Gamma$ for all weights on graphs of these orders. By substitution it includes graphs obtained by iterating these as quotient graphs.

## Reproducing the finite check

Use a 64-bit GCC-compatible compiler with 128-bit integers and checked arithmetic builtins. Keep assertions enabled. Use a fresh working directory containing the two sources. The following commands use a POSIX shell.

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Werror -ftrapv sat_extend.cpp -o sat_extend
g++ -std=c++20 -O3 -Wall -Wextra -Werror -ftrapv clip_exact.cpp -o clip_exact
./sat_extend 11 sats11.txt
./clip_exact sats11.txt > reproduced.txt
```

Compare the resulting table with [clip11.txt](clip11.txt). The generator writes the graph lists to the named file and the counts to standard error. A run with truncated input fails the expected-count test. The two columns displaying numerical minima use floating point only for reporting, with 100 denoting an empty range. The negative column comes from exact integer comparisons. Use the order of eleven in the commands because the verifier expects the full list.

## Sorting the degrees

Use a finite orientation with no directed triangle, row adjacency A, and the symmetric matrix $B=J-A-A^t$, including the diagonal. Put $W=\sum w_i$, $a=Aw$, and $0\le t\le W$. Consider

$$
F(w,t) = w^tBw+6\sum_i w_i(t-a_i)_+-3t^2 .
$$

Nonnegativity of F on this class is equivalent to nonnegativity of $\Gamma$ on the class. Indeed F dominates $\Gamma$ since the difference of positive-part squares there is bounded by $2w_i(t-a_i)_+$ and B includes the diagonal. For the converse, replace each vertex i by a transitive tournament of m equal pieces. The B term then tends to $U[w]$ and the linear penalty is a Riemann sum with limit $6\sum_i\int_0^{w_i}(t-a_i-u)_+\,du$. This transformation preserves the exclusion of short cycles. Holding t fixed during the transformation also shows equality of the two global infima with $W+t=1$.

Let $q$ be the nondecreasing rearrangement of the a values on intervals of lengths $w_i$, with all zero intervals discarded. Direct optimization gives

$$
\min_{0\le t\le W}F(w,t)
   =w^tBw-6\max_{0\le k\le W}\left(\int_0^k q(s)\,ds-\frac{k^2}2\right).
 \tag{2}
$$

In fact the sum of positive parts with weights equals $\max_k(kt-\int_0^k q)$, attained by taking everything below t and any fraction of the ties. Choosing $k=t$ gives the lower bound on F for each t. At a maximum of the expression in parentheses the left slope is nonnegative and the right slope nonpositive. The left slope is at most the right slope because q is nondecreasing, so both vanish at an interior maximum. Hence $k=t$ attains the other maximum too. At 0 and W this last assertion follows directly from $0\le a_i\le W$. This proves (2) including ties.

Consequently the universal assertion is equivalent to the following question solely about ordinary degrees. In every such graph on n vertices, let m be the number of unordered missing vertex pairs and let $d_1\le\cdots\le d_n$ be the outdegrees. Is it true that

$$
6\sum_{i=1}^k d_i\ \le\ 3k^2+2m+n,\qquad 0\le k\le n\,?
 \tag{3}
$$

With unit weights a maximum in (2) occurs at an integer because all interval endpoints and all degree values are integers. Conversely arbitrary rational weights reduce to unit weights by a common scaling and substitution of independent sets, which also preserves diagonal counts. Approximation in F yields the real case. Ordinary outregular graphs with $k=d$ give $3d^2+2nd\le n^2$. In particular the putative inequality excludes a strict excess over $n/3$. At equality, a lexicographic square of an n-vertex d-outregular orientation has $n^2$ vertices and outdegree $d(n+1)$, hence would have strict excess. Trimming the arcs first is allowed. Thus (3) would imply the triangle conjecture. The $+n$ in (3) is essential for this formulation, as the directed four-cycle with $k=1$ shows.

## Removing complementarity

On a fixed finite orientation take row adjacency A, and U the symmetric indicator of missing pairs with distinct endpoints. Put

$$
m=3 A^t y-2Ux-Uy,\qquad n=3 Ax-Ux-2Uy.
$$

The following are equivalent.

1. There are nonnegative w and a threshold t between zero and the mass of w with $\Gamma_A(w,t)<0$.
2. Nonnegative x,y, not both zero, obey the following tests. At each index of positive x require $m>0$ and $2n-m>0$. At each index of positive y require $n>0$ and $2m-n>0$.
3. In item 2 one can relax the two ratio tests to $5n-2m>0$ on the x-support and $5m-2n>0$ on the y-support.

Only the row in question is tested. Both tests apply on the intersection of the supports. The first implication follows from the complementary equations above, discarding indices with both weights zero before extending by zero. For instance, at a positive x-coordinate these equations give $m=1,\ n\ge1$. Item 2 implies item 3 since $5n-2m=(5(2n-m)+m)/2$.

For the converse write $w=2x+y,\ z=x+2y,\ X=\sum x_i,\ Y=\sum y_i$, and $E=x^tm+y^tn$. For $w_i\ge0$,

$$
(t-a)_+^2-(t-a-w_i)_+^2 =
 \max_{0\le r\le w_i}\left(2r(t-a)-r^2\right).
$$

Take $t=Y$ and $a_i=(Aw)_i$. Evaluating all quadratics at $r_i=y_i$ gives

$$
w^t U w-3Y^2+6y^t(Y\mathbf{1}-Aw)-3y^ty
  =4(x^tUx+y^tUy+x^tUy-3y^tAx)=-2E .
$$

Here $A+A^t+U=J-I$ accounts for the diagonal. Replacing $y_i$ by $y_i+s$ changes the i-th term including its factor of three by

$$
2(m_i-2n_i)s-3s^2,\qquad -y_i\le s\le2x_i .
$$

Consequently

$$
\Gamma_A(w,Y)\le -2E+4x^t(m-2n)_++2y^t(2n-m)_+ .
$$

Interchange x and y and reverse all arcs to bound $\Gamma_{A^t}(z,X)$. On adding the two bounds we obtain

$$
\Gamma_A(w,Y)+\Gamma_{A^t}(z,X)
 \ \le\ -2\left(\sum_i x_i D(m_i,n_i)+\sum_i y_i D(n_i,m_i)\right),
 \qquad D(a,b)=2a-2(a-2b)_+-(2a-b)_+ .
$$

For positive a,b, D is the minimum of $2a,b,5b-2a$. Thus the right side is strictly negative under item 3. If the second term is negative, the complementary characterization above applied to the reverse graph and then transposed gives a negative example on the original graph as well. This proves the equivalence for the same finite order, including zero weights.

There is a weighted alternative that keeps the sizes of individual surpluses. Nonnegativity of both clipped functions would imply the nonpositivity of the sum in parentheses for arbitrary x,y. Conversely if this sum is nonpositive for every x,y, the inequalities of item 2 cannot hold. Thus this single inequality on two measures is also equivalent to the clipped bound. In this last test $D(a,b)$ should be used as defined when either argument is negative.

## Two graphs and one rectangular relation

There is an equivalent universal assertion in terms of two finite oriented graphs G and H with no directed triangles, on disjoint vertex sets L and R with positive vertex masses x and y. Both sides are nonempty. Choose a relation $P\subseteq L\times R$. Form the union Q of P with all pairs obtained by moving one of its coordinates forward along one arc of the corresponding graph. At each vertex let d and u denote its internal outgoing and missing masses, with the diagonal omitted. Let p and q count the masses across P and Q at that vertex, using the opposite class.

The profile bound is true for all finite orders if and only if the following inequalities cannot hold at every vertex on both sides.

$$
2d>q,\qquad 4p>2u+q .                                     \tag{4}
$$

We may alternatively replace the first inequality by $15d+2p>u+8q$ and keep the second.

In fact orient L by G and R by the reverse of H. Direct P from R to L, direct all pairs outside Q from L to R, and leave the other cross pairs blank. A directed triangle with two vertices on one side would require an arc from L to R on a pair in Q. Extend x and y by zero to the other class. On L the value of m is $4p-q-2u$, and $2n-m=3(2d-q)$. On R the same identities hold with the roles of m and n reversed. In the relaxed version $5n-2m=15d+2p-u-8q$ on L and analogously on R. Thus either system gives a failure.

Conversely, from a failure use item 2 on a graph with both x and y nonzero. They must both be nonzero by the signs of m and n. Split the weight at every index into a vertex on L for each positive x-coordinate and one on R for each positive y-coordinate. Retain all original directions on different indices, and direct each same-index pair from L to R. The split graph has no short cycle. Internal graphs on L and on the reverse of R give G and H. Take P to consist of the pairs directed from R to L. Every pair directed from L to R lies outside Q. The values of m and n in the test are unchanged by the split, since a new same-index arrow contributes to neither of the positive terms and is not a missing pair. Filling any remaining blank pairs outside $Q$ from $L$ to $R$ can only increase the tested margins, since it removes cross nonadjacencies without changing $P$. This proves the claimed equivalence. In particular a clipped failure on N vertices would give a pair of graphs each of order at most N satisfying (4). The opposite construction may have up to twice as many vertices.

For fixed G, H and P the inequalities are homogeneous linear inequalities in the masses. Scaling gives an equivalent system with each strictly positive margin at least one. This is stronger than simply dropping complementary equalities while retaining only $m,n>0$, which fails by the seven-vertex example above.
