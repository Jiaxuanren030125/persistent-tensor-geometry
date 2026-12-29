# A support table for the four-coordinate comparison

This mathematical supplement preserves the earlier mask construction cited by the [clause proof](../lean/notes/III-ClauseLean.md), [coordinate proof](../lean/notes/III-CoordLean.md) and [rectangle comparison](../lean/notes/III-RectLean.md). The two sections below correspond to Sections 1 and 3 of the project note cited there as Box. The later [paper III.30](../preprints/III/30-FourBox/README.md) uses a different choice of coordinates in the signed completion. For the separate constant-factor gap, see [III.31](../preprints/III/31-PlaneBoxes/README.md).

The formulas below concern the construction and the comparison of intervals. The computational complexity of a reduction additionally depends on the encoding of its input and on the cost of constructing the instance.

## Four coordinates suffice

### From clauses to ordered intervals

Start with a nonempty 3-CNF instance. Replace each literal occurrence $L$ by its own new **positive** variable $t$, then append the clauses $\neg t\lor L$, ordered in groups by the original signed literal $L$. Any solution extends by setting $t$ to the truth value of $L$. Conversely at least one selected occurrence in each original clause has its implication satisfied with $t$ true, hence its old literal is true. Each fresh literal of either sign occurs once. Each old signed literal now occurs in a single consecutive group or is absent. This is the known contiguous SAT problem, see [Alipour and Parsa, Theorem 1](https://arxiv.org/pdf/1805.07724#page=9). The elementary transformation here keeps clauses of sizes two and three and does not need a separate hardness assumption for contiguous SAT.

Write $n,m$ for the numbers of variables and clauses after this transformation and $C_1,\ldots,C_m$ for the ordered clauses. Set


$$
 N=3n+2m+3,\qquad R=N+2,\qquad P=3n+2,\qquad
 D=P+m+1,\qquad H=m+5.
$$


We use the variable mechanism of [Bjerkevik, Botnan and Kerber, §2](https://arxiv.org/pdf/1811.09165v2#page=3). The changes are a two-row way to force the common clause coefficient, two auxiliary slots per clause and a simultaneous four-coordinate realization. The sign rows of the forward matrix can be unrestricted. Independence of the reverse columns suffices.

### A single list of inner points

Use one point $p_x\in[0,R]^4$ per inner index $x$ in the following table. All coordinates are integers. Name the first two coordinates $u,v$ and the last two $z,w$.

| Slot $x$ | $p_x$ |
|---|---|
| $e$ | $(1,D+1,H,2)$ |
| $f$ | $(1,D+1,0,3)$ |
| $d$ | $(D,D,2,2)$ |
| $a_i^+,b_i,a_i^-$, at positions $j=3i-1,3i,3i+1$ respectively | $(j,P+1-j,z_x,w_x)$ |
| $p_i^{\rm pre}$ for clause $i$ | $(P+i,D-i,0,4+m-i)$ |
| $p_i^{\rm post}$ for clause $i$ | $(P+i,D-i,4+i,0)$ |

Use $(z_x,w_x)=(0,0)$ for a middle slot $b_i$. For a literal whose occurrence interval is $[l,r]$ use $(3+l,3+m-r)$. For an absent literal use $(H-1,H-1)$. In particular every literal has both last coordinates at least three. The last two coordinates of an occurring literal satisfy


$$
       z_x\le 3+c,\quad w_x\le 3+m-c
       \quad\Longleftrightarrow\quad x\text{ is a literal of }C_c .
$$


### Outer points and simultaneous supports

Use one outer point for each of $0,*,i^+,i^-,C_c$. Add $N-(2+2n+m)=n+m+1$ new outer points. Repetitions are allowed. Set $q_y=L_y+R{\bf1}$ so that the two allowed supports are


$$
  A_{yx}\text{ allowed}\iff p_x\ge L_y,\qquad
  B_{xy}\text{ allowed}\iff p_x\le L_y+2R{\bf1}.
$$


For a sign let $[a,b]$ be the pair of consecutive positions of its literal and its middle slot. Put

| Outer $y$ | $L_y$ |
|---|---|
| $0$ | $(1-2R,0,2,2)$ |
| $*$ | $(0,D+1,0,2-2R)$ |
| $i^\sigma$ | $(b-2R,P+1-a-2R,0,0)$ |
| $C_c$ | $(P+c,D-c,3+c-2R,3+m-c-2R)$ |
| New | $(0,0,0,0)$ |

Here is the full list of consequences. Write $b_{\rm all}=\{b_i\}$ and abbreviate $p_i^{\rm pre},p_i^{\rm post}$ by $r_i,s_i$. All entries inside a displayed support may be zero.

| $y$ | Row $A_y$ may use | Column $B_y$ may use |
|---|---|---|
| $0$ | $e,d$ and all literals | $e,f$ |
| $*$ | $e,f$ | $e,d,b_{\rm all}$ and all $s_i$ |
| $i^\sigma$ | All slots | $a_i^\sigma,b_i$ |
| $C_c$ | $d,r_c,s_c$ | $d,f,b_{\rm all}$, literals of $C_c$, $r_i$ for $i>c$, $s_i$ for $i<c$ |
| New | All slots | All slots |

For row zero the lower bounds on $z,w$ remove $f$, the middle slots and all corrections. Its reverse test is $u\le1$. For $*$ the lower bound on $v$ selects $e,f$, and $w\le2$ removes $f$, every literal and every $r_i$ in reverse. For the signs the two reverse bounds on $u,v$ select $a\le j\le b$, excluding $e,f$ by $v$ and $d,r_i,s_i$ by $u$. For clause $c$ the forward bounds on $u,v$ require $i\ge c$ and $i\le c$ for auxiliary slots. The reverse bounds on $z,w$ select precisely the listed literals and give $4+m-i\le3+m-c$ for $r_i$ and $4+i\le3+c$ for $s_i$. This proves all four tests including the endpoints. The remaining inequalities follow from $0\le p_x\le R{\bf1}$.

### Why the matrix problem is equivalent to satisfiability

First keep only the old outer indices and ask for $AB=I$ on this entire rectangular product. Necessity follows from four facts.

1. The $(0,0)$ and $(*,*)$ entries use only $e$. In particular $A_{0e}B_{e*}\ne0$. The $(0,*)$ zero uses exactly $e,d$, so $A_{0d}\ne0$. This explains the extra outer index.
2. For each variable, the two sign columns of $B$ are independent because $AB=I$. They cannot both use only $b_i$. For each sign the $(0,i^\sigma)$ zero reads $A_{0,a_i^\sigma} B_{a_i^\sigma,i^\sigma}=0$. Thus at most one of the two literal coefficients in row zero can be nonzero.
3. The diagonal $(C_c,C_c)$ uses only $d$, so $B_{d,C_c}\ne0$. Neither correction at $c$ can occur there.
4. The $(0,C_c)$ zero uses $d$ and precisely the literals of $C_c$. Since its $d$-term is nonzero, some literal in the clause has nonzero row-zero coefficient. Declare these signs true and assign unused variables arbitrarily.

Conversely the following explicit integer rows and columns work over every field. In this display a slot denotes its coordinate vector or coordinate functional, according to its side. For each clause let $a(c)$ be a selected true literal slot.


$$
\begin{array}{ll}
 A_0=e+d+\sum_{\rm true\ signs}a_i^\sigma, & B_0=e-f,\\
 A_*=e+f, & B_*=e-d+\sum_i s_i,\\
 A_{C_i}=d+r_i+s_i, & B_{C_c}=d-a(c)-\sum_{i>c}r_i-\sum_{i<c}s_i .
\end{array}
$$


For a true sign take its row and column both equal to $b_i$. For the opposite sign use its own literal for both. All entries respect the table. In the clause block the dot product is $1-\mathbf1_{i>c}-\mathbf1_{i<c}$. In the $*$ column each clause row gives $-1+1$, and row zero gives $1-1$. In column zero the $*$ row gives $1-1$. A selected literal meets row zero and no sign row, so every clause column is orthogonal to those rows after the $d$-term is included. The remaining diagonals and zeros follow by disjoint supports. The product is the full identity, including in characteristic two.

The rectangular $B$ is injective, and its image is complementary to $\ker A$. Add a basis of that kernel as columns of $B$ and invert to obtain the square $A$ with the required old rows. Both new supports are unrestricted. Conversely restriction of any square inverse pair preserves the full product on the old outer block. There are only linearly many indices and $O(\log N)$ bits per coordinate.

### From the algebra to the metric

For free modules $A$ takes source generators at $p_x$ to target generators at $q_y$ after translation. A nonzero coefficient is possible exactly when $q_y\le p_x+\delta{\bf1}$. The opposite condition is $p_x\le q_y+\delta{\bf1}$. At a common sufficiently high grade the two matrices must be inverses. Conversely inverse matrices with these supports define the maps by evaluating on generators. At integer input coordinates the masks are constant on $[R,R+1)$. A no instance has $d_I\ge R+1$, a yes instance $d_I\le R$. This argument handles the infimum and works over all fields. Checking guessed matrices over a fixed finite field takes polynomial time.

All $q_y$ are in $[-R,2R]^4$ and all $p_x$ in $[0,R]^4$. Translate both lists by $R{\bf1}$ to get nonnegative coordinates in $[0,3R]^4$. Split each translated point into $(l,u)\in\mathbb R^2\times\mathbb R^2$. Replace it by


$$
                  [\,l,(8R+8){\bf1}+u\,).
$$


The common point $3R{\bf1}$ and every shift through $2(R+1)$ belong to every rectangle. The common-region argument in the section on box morphisms below therefore applies with no change. This proves the planar claim with bounded integer rectangles and all multiplicities explicit. Padding the points by constant coordinates gives all larger free dimensions. Padding a rectangle by a common sufficiently long interval yields the higher box dimensions at this threshold. The numerical bounds also show hardness with unary integer data.


## Box morphisms, compositions and NP membership

For half-open boxes $I=[a,b)$ and $J=[c,d)$, a map $I\to J(\delta)$ between their indicator modules has dimension one precisely if


$$
          c\le a+\delta{\bf1}< d \le b+\delta{\bf1}
$$


coordinatewise. The image of $a$ determines the entire map. If $a+\delta{\bf1}$ is outside the target it vanishes. If $d_j>b_j+\delta$ take the grade obtained from $a$ by setting the $j$-th coordinate to $b_j$. The target is still alive there while the source has died, forcing zero. Conversely the constant scalar on the overlap extended by zero respects all arrows. Empty input boxes can simply be removed.

On the common-region instances and $\delta\le R+1$, the strict membership test is automatic. The other two inequalities use the same direction on lower and upper corners. At the common point $3R{\bf1}$ in §1 or $4R{\bf1}$ in §A, its translate and its double translate, every summand is present, so evaluation of the two composites gives the full two ordinary matrix products. Evaluation is faithful for each double-shift entry because a possible nonzero component has constant nonzero scalar there. This establishes sufficiency as well as necessity. The relevant overlap for an allowed map has the source minimum. In the hard instances the same common grade also handles every forbidden map.

For arbitrary bounded half-open boxes, guess one scalar per allowed ordered pair in each direction. At every source minimum $a_i$, use the actual live intermediate boxes at $a_i+\delta{\bf1}$ and final boxes at $a_i+2\delta{\bf1}$. Compare both compositions with the respective structure maps. Testing these generators suffices. The gates are constant on a short right-hand interval, since lower endpoints are closed and upper endpoints open. Equality at a death excludes the summand already at the queried shift. Feasibility at any smaller shift extends by structure maps. This gives NP membership under the infimum convention. Applying unrestricted inverse matrix products outside the common-region family would generally be invalid.
