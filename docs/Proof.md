# Mathematical Proof Guide: Macroscopic Permutation Cycles Without Superfluidity in the Three-Dimensional Bose–Hubbard Model

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Verification](Verification.md) ·
[Physical-unit check](../scripts/Units.lean) ·
[Finite arithmetic check](../scripts/finite_checks.py)

This document gives a self-contained mathematical exposition of the formal
proof of [`Mott.separation3D`](../Solution.lean#L168) and
[`Mott.one_body_bound`](../Solution.lean#L185), together with the eleven
supporting theorems verified via [`comparator.json`](../comparator.json).
Every named theorem or lemma links directly to its Lean 4.36.0 declaration in
`Challenge.lean`, `Solution.lean`, or `Mott/`. Because the thirteen public
comparison targets bundle multiple properties for interface clarity, the proof
term of `Mott.separation3D` sometimes invokes the underlying internal lemmas
directly rather than passing through the bundled public wrapper.

## Overview of the logical chain

1. **Canonical trace and two path representations (§1).** The first stage passes
   from the full canonical occupation basis (with no occupation cutoff) to
   labelled particle histories closed by a permutation at the imaginary-time
   cut, proves the exact twist-curvature identity
   $F_{i,L}''(0) = \mathbb{E}[W_i^2] / B$, and establishes fixed-volume
   convergence of a discrete-time routing representation to the continuous-time
   partition function, one-body correlations, total-displacement generating
   function, and distinct-pair cycle probability.
2. **Spacetime activity and canonical projection (§2).** Recording every
   spacetime cell that deviates from motionless single occupancy yields uniform
   exponential activity bounds across all occupation sectors and real tilts,
   decomposes every locally routed closed film into non-adjacent connected
   active components, and compares particle-number sectors uniformly via
   insertion and deletion of full-time stationary vacancies.
3. **Exponential charge decay and one-body operator norm (§3).** Isolating
   active components touching the endpoints of an open insertion proves
   exponential decay of $G_L(x, y)$ (and hence a volume-uniform $\ell^2$
   operator-norm bound $B_0$), while tilting total displacement by $a = \pm 3$
   deduces exponential decay of the equilibrium stiffness from the invariance of
   small closed components.
4. **Rare two-hop exchanges and conditionally uniform real wiring (§4).** At
   weak hopping, zero-hop columns, multi-hop clusters, and large supports are
   suppressed, isolating eligible positive-delay nearest-neighbor round trips on
   the trial calendar as candidate swaps and coupling fair coins at the launch
   microstep without altering the conditional law of the physical permutation
   or resampling across turns.
5. **Simultaneous exit bounds, pin induction, and 3D spatial energy (§5).** A
   fourth-power exit inequality for binary switches with input-dependent exit
   sets combines with a conditioned one-point flux equation and maximum
   principle after exposing unpinned cycles; spatial fluctuations are controlled
   by hierarchical three-dimensional box averaging around sparse defect trees,
   closing the downward pin-avoidance induction and bounding short-arc escapes
   to distant boxes.
6. **Local path-insertion swaps and stratified reservoir extraction (§6).**
   Averaging over a normalized menu of region-constrained endpoint-exchanging
   tracks inside macroboxes induces commuting local swap involutions, yields
   local balance identities at two well-separated cycle-length cutoffs, forces
   the expected same-cycle fraction inside a macrobox above $1/3$, and applies
   stratified sampling outside a sparse absorbing reservoir to deduce a
   volume-independent lower bound on the expected largest-cycle fraction and
   hence on $P_{2,L}$.
7. **Unified parameter schedule and order of limits (§7).** The final stage
   selects the dimensionless spatial branching constants, the fixed
   exchange-time scales for any $s \ge s_0$, the weak-hopping radius $r_0(s)$,
   the integer torus length scales $L \ge 3$, and the microstep refinement so
   that all charge and cycle inequalities hold simultaneously, passing first to
   continuous time ($n \to \infty$ at fixed $L$) and then to the thermodynamic
   limit ($L \to \infty$ along all integers).

---

## 1. Canonical trace, units, and two path representations

### 1.1. Model, units, and quantifier order

Let $\Lambda_L = (\mathbb{Z} / L\mathbb{Z})^3$ be the three-dimensional periodic
cubic torus of side length $L \ge 3$, with volume $V = L^3$ and canonical
particle number $N = V$. For $L \ge 3$, the forward and backward steps along
each coordinate axis reach distinct neighbors, so `Edge L` contains exactly
$6 L^3$ directed nearest-neighbor bonds representing each undirected bond once
in each orientation ([`nearest_iff`](../Mott/Model.lean#L30)).

In physical units with on-site repulsion $U > 0$ and hopping $t = U r$, the
dimensionless inverse temperature used throughout Lean is
$B = \beta_{\mathrm{phys}} U = s / (2 r^2)$, so that
$\beta_{\mathrm{phys}} = s / (2 U r^2)$ and $2 \beta_{\mathrm{phys}} t^2 / U = s$.
Since $H_{\mathrm{phys}} = U H$, the thermal operator
$e^{-\beta_{\mathrm{phys}} H_{\mathrm{phys}}} = e^{-B H}$, the canonical
partition function $Z_L$, the one-body correlation $G_L(x, y)$, the permutation
distribution `prob`, and the total winding distribution are independent of $U$,
while the physical free energy and equilibrium stiffness scale by $U$:

$$
F_{\mathrm{phys}, i, L}(\varphi) = U \cdot \mathrm{freeEnergy}(L, r, B, i, \varphi),
\qquad
\Upsilon_{i, L} = U \cdot \mathrm{stiffness}(L, r, B, i)
  = \frac{L^2}{\beta_{\mathrm{phys}} V} \mathbb{E}\bigl[W_i^2\bigr].
$$

Replacing the volume-uniform prefactor $C$ by $\max(1, U) C$ yields both
exponential bounds in physical units without changing $s_0$, $r_0(s)$, $c$, or
$B_0$; the physical-unit conversion of `Mott.separation3D` (including two-sided
twist differentiability of the physical free energy, $U$-scaling of stiffness,
and the expanded cycle-sum formula for $P_2$) is verified directly from
`Solution` in [`scripts/Units.lean`](../scripts/Units.lean).

In [`Mott.separation3D`](../Solution.lean#L168), the quantifiers are ordered
strictly as follows: first a finite real threshold $s_0 > 0$ is fixed; then for
every real $s \ge s_0$, a positive radius $r_0(s) > 0$ is chosen; then for
every real $0 < r \le r_0(s)$ with $B = s / (2 r^2) \in (0, \infty)$, there
exist positive constants $C, c > 0$ valid uniformly for all integers $L \ge 3$,
all sites $x, y \in \Lambda_L$, and all three coordinate axes
$i \in \mathrm{Fin}\thinspace 3$, together with
$0 < \liminf_{L \to \infty} P_{2, L}$ along `atTop` on $\mathbb{N}$.

### 1.2. Full occupation basis and labelled permutation law

Let `States L = Occ (Site L) V` denote all functions $u : \Lambda_L \to \mathbb{N}$
summing to $V$, including states where all $V$ particles occupy a single
site. For each occupation $u$, let $\mathrm{seam}(u) = \prod_x u_x!$ (`seamFactor u`). The
labelled configurations `Named L = Fin V → Site L` with occupation $u$ number
$V! / \mathrm{seam}(u)$ ([`occupation_surj`](../Mott/Occupation.lean#L62),
[`labels_count`](../Mott/Occupation.lean#L117)). Defining the column-normalized
embedding `inclusion` onto the symmetric subspace yields orthonormal columns
and the exact intertwining identity
`move V a b * inclusion = inclusion * boson V a b`
([`move_intertwines`](../Mott/Hops.lean#L137)), where `boson V a b` has matrix
entry $\sqrt{u_a v_b}$ whenever $v = u - \delta_a + \delta_b$ (representing
$b_b^\dagger b_a$ with row index $u$ as initial state and column index $v$ as
final state; in particular `boson V y x` represents $b_x^\dagger b_y$).

Closing the labelled thermal trace by a permutation $\sigma \in S_V$ via
$X_{\mathrm{final}} = X_{\mathrm{initial}} \circ \sigma$ gives the permutation
probability

$$
p_L(\sigma)
  = \frac{1}{V! \thinspace Z_L} \sum_{X \in \mathrm{Named}(L)}
      \bigl(e^{-B H_{\mathrm{lab}}}\bigr)_{X, X \circ \sigma}.
$$

Summing the numerator traces
$\sum_{X} (e^{-B H_{\mathrm{lab}}})_{X, X \circ \sigma}$ over $\sigma \in S_V$
and dividing by $V!$ recovers $Z_L$
([`partition_trace`](../Mott/Canonical.lean#L23)), so
$\sum_{\sigma \in S_V} p_L(\sigma) = 1$; inserting `move V y x` at
the time cut recovers $G_L(x, y)$
([`onebody_trace`](../Mott/Canonical.lean#L27)), and every permutation carries
strictly positive probability ([`prob_pos`](../Mott/Model.lean#L22)). Even at
zero hopping ($r = 0$), particles sharing a site may be permuted at the cut
([`zero_hop_trace`](../Mott/Insertion.lean#L94)), so the zero-hopping law is
not concentrated on the identity permutation; for $B = 0$ and $N = V = 27$,
exact enumeration confirms $P_2(0) = 1 / 28$
([`scripts/finite_checks.py`](../scripts/finite_checks.py)).

For any permutation $\sigma \in S_V$, grouping `pair σ` by distinct orbits
yields

$$
\mathrm{pair}(\sigma)
  = \frac{\sum_{\mathcal{C}} \lvert \mathcal{C} \rvert (\lvert \mathcal{C} \rvert - 1)}{V (V - 1)}
$$

([`pair_by_cycles`](../Mott/Model.lean#L46)). Averaging over any distribution
$p$ on $S_N$ ($N \ge 2$) satisfies the exact finite-size relations
$\mathbb{E}[\mathrm{tag}] = 1 + (N - 1) \mathbb{E}[\mathrm{pair}]$
([`tag_pair`](../Mott/Counting.lean#L29)) and
$(\mathbb{E}[\lambda_{\max}])^2 \le \mathbb{E}[\mathrm{pair}] + 1 / N$
([`largest_pair`](../Mott/Counting.lean#L76)), where $\lambda_{\max}$ is the
largest cycle-volume fraction. Notably, merely knowing that every cycle has
length diverging as $V / \log L$ does not imply $\liminf P_{2,L} > 0$: if $V$
is partitioned into $j \to \infty$ cycles of equal length $V / j$ with
$j = o(V)$, every tag
length diverges while $P_{2,L} = (V / j - 1) / (V - 1) \to 0$.

### 1.3. Nonnegative path series and equilibrium twist curvature

Adding the diagonal shift $\lambda = B V^2$ turns $\lambda I - B H_{\mathrm{lab}}$
into a nonnegative matrix whose exponential series defines a joint probability
law `mass` over finite ordered histories `(σ, X, w)` of single-particle hops
and stay events. Replacing the closure condition by one unweighted hop
`move V y x` yields `openMass`, whose sum equals $G_L(x, y) \ge 0$
([`open_series`](../Mott/Insertion.lean#L32)).

On every closed history with positive mass, the total displacement $D_i$ along
axis $i$ satisfies $D_i = L W_i$ and $L \lvert W_i \rvert \le \mathrm{hops}(w)$,
where $W_i \in \mathbb{Z}$ is the total signed crossing of the seam
$L - 1 \leftrightarrow 0$ summed over all particles
([`winding_eq`](../Mott/Winding.lean#L98),
[`winding_bound`](../Mott/Winding.lean#L138)). Under the twisted Hamiltonian
`twistedH`, which attaches phase $\exp(\mathrm{i} (\varphi / L) \mathrm{step}(e, i))$
to each directed hop $e$ along axis $i$, `twistedH` is Hermitian and writing
$A = -B H(\varphi) / 2$ gives $e^{2A} = e^A (e^A)^\dagger$, so
$Z_L(\varphi) = \mathrm{Tr}\thinspace e^{-B H(\varphi)}$ is strictly positive
and real for every real $\varphi$ ([`twistedZ_pos`](../Mott/Model.lean#L73)).
The same path measure produces the exact characteristic function
$Z_L(\varphi) / Z_L = \mathbb{E}[e^{\mathrm{i} \varphi W_i}]$
([`characteristic`](../Mott/Character.lean#L96)). Controlling the cosine series
and its first two derivatives by a summable majorant proves two-sided
differentiability (`HasDerivAt`) of
$F_{i,L}(\varphi) = -B^{-1} \log Z_L(\varphi)$ at $\varphi = 0$:

$$
F_{i,L}'(0) = 0,
\qquad
F_{i,L}''(0) = \frac{\mathbb{E}\bigl[W_i^2\bigr]}{B},
\qquad
\mathrm{stiffness}(L, r, B, i)
  = \frac{L^2}{V} F_{i,L}''(0)
  = \frac{L^2 \thinspace \mathbb{E}\bigl[W_i^2\bigr]}{B V}
$$

([`free_curvature`](../Mott/Curvature.lean#L103),
[`stiffness_curvature`](../Mott/Curvature.lean#L121)).

### 1.4. Discrete-time routing films and continuous-time limit

To track spacetime support and local particle wiring simultaneously, split the
period $B = (m + 1) w$ into $m + 1$ layers of width $w$, each subdivided into
$n + 1$ microsteps of duration $\delta = w / (n + 1)$. For a rate matrix $\Gamma$
and centering parameter $h \in \mathbb{R}$, define the microstep matrix on
labelled configurations by

$$
S(\delta)_{X, Y}
  = e^{-\delta D_h(u(X))}
    \prod_{j=1}^{p} \bigl(\mathbf{1}_{X_j = Y_j} + \delta \Gamma_{X_j, Y_j}\bigr),
\qquad
D_h(u) = \sum_{x \in \Lambda_L}
  \left(\frac{1}{2}(u_x - 1)^2 - h(u_x - 1)\right).
$$

The shifted potential $D_h(u)$ differs from the microscopic interaction
$\sum_x u_x(u_x - 1)/2$ by $-(1/2 + h)(p - V)$, which vanishes identically in
the canonical sector $p = V$. Because multiple simultaneous hops contribute
$O(\delta^2)$, $S(\delta) = e^{\delta S'(0)} + o(\delta)$, and telescoping the
product at fixed volume $L$ (with local capacity $K \ge V$ accommodating all
canonical states) proves convergence as $n \to \infty$ of the closed routing
sum `boardSum` to $Z_L$, and of the open-insertion and tilted routing sums
divided by the closed sum to $G_L(x, y)$ and the total-displacement moment
generating function $\mathbb{E}[e^{a D_i}]$
([`board_open`](../Mott/Board.lean#L65),
[`displacement_mgf`](../Mott/Tilt.lean#L91),
[`mesh_observables`](../Solution.lean#L108)). Keeping track of per-slot
permutations across microsteps—where each fixed destination array has exactly
$\mathrm{seam}(v)$ compatible wirings weighted uniformly—identifies the cut
permutation average and proves convergence to $P_{2,L}$
([`reel_trace`](../Mott/ReelTrace.lean#L42),
[`actual_pair`](../Mott/Actual.lean#L55),
[`mesh_P₂`](../Mott/Mesh.lean#L91)).

---

## 2. Spacetime activity bounds and canonical projection

### 2.1. Uniform fixed-support bounds and component factorization

A spacetime cell is a pair $(j, x) \in \mathrm{Fin}(m + 1) \times \Lambda_L$.
A cell is called **inactive** (`Clear`) if throughout all $n + 1$ microsteps of
layer $j$ (including arrivals at the last microstep), site $x$ holds exactly
one particle that never leaves and receives no incoming hop; otherwise it is
**active**. The set of active cells of a routing film is its `support` $A$.

Whenever $w \ge 512$, $\lvert h \rvert \le 3/8$,
$0 \le r \le r_{\max}(w) = e^{-w/8 - 3} / 1536$ (`rateRadius w`), and each
directed bond rate is tilted by $e^{a\thinspace\mathrm{step}_i}$ with
$\lvert a \rvert \le 3$, summing all routing films across **all**
particle-number sectors with exact active support $A$ yields

$$
0 \le \mathrm{activity}(K, n, \Gamma, h, w, g, A)
  \le \exp\!\left(-\frac{w}{32} \lvert A \rvert\right)
$$

for both closed (`glue`) and open (`openJoin`) joins
([`activity_bound`](../Mott/Board.lean#L46),
[`spacetime_activity`](../Solution.lean#L125)). Because occupations are
integers, the single-site penalty obeys $D_h \ge \lvert u_x - 1 \rvert / 8$;
any hop pays a small rate factor at both endpoints, while a hop-free active
cell remains away from unit occupancy across the entire layer. Crucially, the
bound is independent of the local capacity $K$, the microstep refinement $n$,
the layer count $m$, and the torus side length $L \ge 3$.

Using the static spacetime adjacency graph (nearest neighbors within a layer
and periodic vertical neighbors at the same site), active supports partition
into pairwise **non-adjacent** connected components. Because inactive cells
hold unit occupancy and no nearest-neighbor hop crosses the active–inactive
boundary, for every locally routed closed film (in particular every closed film
of positive weight under $\Gamma_{\mathrm{cub}}$ or $\Gamma^{(i, a)}$), each
connected active component extends uniquely by motionless single occupancy
outside its support, and every such closed film factors uniquely into a polymer
gas of pairwise non-adjacent connected active components
([`film_gas`](../Mott/Decompose.lean#L106)). Each cell has at most 9 neighbors
including itself; an inductive vertex-inclusion bound shows that even after
multiplying weights by $e^{2 \lvert A \rvert}$, the sum of all closed
components touching a given root cell is at most $1 / 2048$
([`Catalogue.light_hits`](../Mott/Light.lean#L69)).

### 2.2. Canonical projection via stationary vacancies

Write $q = p - V$ for the excess particle number and $Z_q(h)$ for the routing
sum in charge sector $q$ at chemical shift $h$. Shifting $h$ multiplies
$Z_q(h)$ by $e^{B q \Delta h}$ without changing any relative weight inside
$q = 0$. Comparing stationary single-column vacancies and doublons at
$h = \pm 1/8$ and applying the intermediate value theorem chooses
$h \in [-1/8, 1/8]$ with zero mean excess charge (valid for all $K \ge 2$).

Consider an isolated full-time stationary vacancy component (a single empty
site across all $m + 1$ layers whose neighboring spacetime cells are inactive).
Let $X$ count realized isolated stationary vacancy components and let $Y$ sum
the candidate weights of sites where such a component can be inserted. Double
counting
insertion against deletion relates adjacent charge sectors via

$$
\mathbb{E}\bigl[X \thinspace \mathbf{1}_{\lbrace q + 1 > k \rbrace}\bigr]
  = \mathbb{E}\bigl[Y \thinspace \mathbf{1}_{\lbrace q > k \rbrace}\bigr]
$$

([`Catalogue.slides`](../Mott/Toggle.lean#L124)). Single-component deletion
identities and variance bounds ([`Catalogue.variance_le`](../Mott/Mean.lean#L122))
show that $\mathbb{E}[X] \ge c_0 V$ while $q$, $X - \mathbb{E}[X]$, and
$Y - \mathbb{E}[X]$ each have variance $O(V)$. Consequently every individual
sector probability is $O(V^{-1/2})$, and stepping charge from the $O(\sqrt{V})$
window back to $q = 0$ incurs at most $e^{O(1/\sqrt{V})}$ loss per step over
$O(\sqrt{V})$ steps, giving $\Pr(q = 0) \ge c_1 V^{-1/2}$. This establishes the
two uniform comparison bounds of [`cubic_sectors`](../Mott/Charge.lean#L58) and
[`canonical_projection`](../Solution.lean#L139):

$$
Z_q(h) \le C \thinspace Z_0(0),
\qquad
\sum_{q} Z_q(h) \le C \sqrt{V} \thinspace Z_0(0),
$$

uniformly in $K \ge 2$ and $n$ for all sufficiently large $L$ (matching $K$ to
$V = L^3$ via [`MeshSize.project`](../Mott/ProjectedMesh.lean#L67)). The
first bound absorbs bounded-charge background complements without any volume
factor, while the second bound transfers exponentially rare global events from
the grand sum to the canonical ensemble.

---

## 3. Exponential decay of one-body correlations and stiffness

### 3.1. Open correlation and uniform $\ell^2$ operator norm

In $G_L(x, y)$, the open insertion `openJoin y x` connects site $y$ at the end
of the period to site $x$ at the start. Retaining only the active components
that touch the four endpoint cells (at $x$ and $y$ in the first and last
layers) factors each film into a kept open cluster of excess charge $q$ and a
closed complement of excess charge $-q$
([`open_factor`](../Mott/Core.lean#L120)). The complement weight is bounded by
$Z_{-q}(h) \le C Z_0(0)$ using the first canonical projection bound, paying no
volume factor.

Summing differences of any site function along each hop telescopes by particle
conservation to the endpoint difference. Choosing indicator functions of metric
balls of every integer radius shows that the kept open cluster must contain a
hop crossing every distance shell between $x$ and $y$; since each hop activates
both endpoints and changes $\mathrm{dist}$ by at most $1$, the kept support
satisfies $\lvert A \rvert \ge \mathrm{dist}(x, y)$
([`open_distance`](../Mott/DistanceFilm.lean#L77)). Extracting
$e^{-\mathrm{dist}(x, y)}$ from the fixed-support bound leaves a rooted sum
bounded by $2$ (including the empty support when $x = y$). Passing to
$n \to \infty$ gives $\lvert G_L(x, y) \rvert \le C e^{-\mathrm{dist}(x, y)}$
(explicit decay rate $c = 1$) for large $L$
([`large_G`](../Mott/OpenDecay.lean#L95)).

For the complex one-body density operator on $\ell^2(\Lambda_L)$, setting
$q_{\ast} = e^{-c} < 1$ and summing two-sided geometric series along each of
the three coordinate axes bounds every row and column $\ell^1$ sum by
$B_0 = C (2 / (1 - q_{\ast}))^3$, yielding a volume-uniform operator-norm bound
and hence $\lVert G_L \rVert / L^3 \to 0$
([`ChargeAt.uniform`](../Mott/OneBody.lean#L19),
[`one_body_bound`](../Solution.lean#L185)).

### 3.2. Total displacement tilting and equilibrium stiffness

Any closed active component with $\lvert A \rvert < L$ misses at least one
coordinate value along axis $i$. Cutting the periodic coordinate at that
missing slice lifts the component to $\mathbb{Z}$, where the signed displacement
is a discrete gradient whose sum over a closed component vanishes identically.
Hence every component with $\lvert A \rvert < L$ has identical weight under
real tilting $a = \pm 3$ ([`tilt_small`](../Mott/Gauge.lean#L95)).

Components of size at least $L$ have total tilted weight at most
$(m + 1) L^3 e^{-L} \le 1/2$ for all sufficiently large $L$. Letting
$M_{\mathrm{new}}$ and $M_{\mathrm{old}}$ denote the maxima over all charge
sectors of the tilted and untilted partition sums, separating out one changed
component gives

$$
M_{\mathrm{new}} \le M_{\mathrm{old}} + \frac{1}{2} M_{\mathrm{new}}
$$

([`Catalogue.replace_le`](../Mott/Replacement.lean#L63)), so
$M_{\mathrm{new}} \le 2 M_{\mathrm{old}} \le 2 C Z_0(0)$. Passing to
$n \to \infty$ bounds $\mathbb{E}[e^{\pm 3 D_i}] = \mathbb{E}[e^{\pm 3 L W_i}]$
uniformly in $L$. Because $W_i \in \mathbb{Z}$ satisfies

$$
e^{L} W_i^2 \le e^{3 L W_i} + e^{-3 L W_i},
$$

combining with the curvature formula gives
$0 \le \mathrm{stiffness}(L, r, B, i) \le C e^{-L}$ (explicit decay rate
$c = 1$) for large $L$
([`large_stiffness`](../Mott/StiffDecay.lean#L69)). Taking the finite maximum
over the finitely many remaining small side lengths $L \ge 3$ completes
[`charge_layers`](../Mott/ChargeDecay.lean#L39) and
[`charge_decay`](../Solution.lean#L152) for **every** fixed $s > 0$.

---

## 4. Rare two-hop exchanges and conditionally uniform real wiring

### 4.1. Suppressing non-exchange clusters and registering round trips

Restrict to layer width $512 \le w \le 1024$, $\lvert h \rvert \le 3/8$, and
$0 \le r \le r_{\ast} := r_{\max}(1024)$. In any positive-weight (locally
routed) closed film, a connected active component cannot have exactly one hop.
Any component touching a root cell that has zero hops (one or more adjacent
full-time columns), three or more hops
(including three-hop winding triangles at $L = 3$), or support size at least
$d_{\mathrm{cut}}$ has exponentially weighted sum bounded by

$$
\frac{e^{-(m + 1)} + (r / r_{\ast})^3 + (r / r_{\ast})^2 e^{-d_{\mathrm{cut}}}}{2048}
$$

([`Thin.exceptional`](../Mott/Thin.lean#L125)). The remaining dominant
non-exceptional events are eligible isolated positive-delay two-hop
nearest-neighbor round trips launched on the trial calendar: starting from unit
occupancy at a nearest-neighbor pair $(x, y)$, one particle hops $x \to y$ and
after $g \ge 1$ microsteps one of the two particles at $y$ hops back $y \to x$.
(Same-microstep simultaneous exchanges of weight $(\delta r)^2$, off-calendar
components, and cut-crossing clusters are separated out and retained as
residual events.) Because the intermediate vacancy–doublon pair has exact unit
interaction energy independent of $h$, summing over the two return choices and
$1 \le g \le d_{\mathrm{cut}} (n + 1)$ gives candidate weight

$$
\alpha = 2 w r^2 \thinspace \delta \sum_{g = 1}^{d_{\mathrm{cut}} (n + 1)} e^{-\delta g},
$$

([`bellRate_eq`](../Mott/TickRate.lean#L55)), with
$\delta \sum_{g=1}^{d_{\mathrm{cut}}(n+1)} e^{-\delta g} \in [1/4, 1]$
for $512 \le w \le 1024$, $n + 1 \ge 2048$, and $d_{\mathrm{cut}} \ge 1$, hence
$\alpha \in [\tfrac{1}{2} w r^2, 2 w r^2]$
([`bellRate_bounds`](../Mott/TickRate.lean#L67)). Over the period
$B = (m + 1) w = s / (2 r^2)$, summing over both bond orientations
($2 (m + 1) \alpha \in [s/2, 2s]$) and weighting by the fair-coin swap
probability $1/2$ yields a cumulative candidate swap weight of order
$s = 2 \beta t^2 / U$ per undirected bond, matching the perturbative two-hop
exchange scale $2 t^2 / U$ (with per-block trial frequency bounds proved in
[`Timing.frequency`](../Mott/Blocks.lean#L129)).

### 4.2. Physical window acceptance and clock compression

Partition the $m + 1$ layers into $Q$ time blocks of length
$b_{\mathrm{blk}} + 2 d_{\mathrm{cut}}$, keeping $b_{\mathrm{blk}}$ interior
trial layers separated by buffer zones of $d_{\mathrm{cut}}$ layers on each
side. Inside a finite spatial window touching $e$ directed bonds, comparing
realized calendar events against an independent reference lottery assigning
no-event probability $1 / (1 + e \alpha)$ and probability
$\alpha / (1 + e \alpha)$ to each directed bond bounds collision losses among
eligible candidates by $(e \alpha)^2$ per trial
([`Calendar.proposal_bound`](../Mott/Calendar.lean#L112)),
while whole-window residual, omitted-layer, cut-crossing, and finite-mesh
simultaneous-exchange contributions are controlled separately
([`Thin.strays_bound`](../Mott/StrayRate.lean#L84),
[`MeshSize.trial_windows`](../Mott/Trials.lean#L76),
[`Timing.frequency`](../Mott/Blocks.lean#L129)). Window failures are not
assumed independent across boxes; instead, in the grand ensemble under the
window-size, mesh, and $\le e^{-2 q_0} / 2$ reference-failure hypotheses, for
windows pairwise separated by distance at least $2 R_{\mathrm{sep}} \ge 4 q_0$,
spatial separation and active component bounds yield a simultaneous failure
bound of at most $2 e^{(2 - q_0) k}$ for any $k$ windows
([`Timing.simultaneous`](../Mott/TimeChoice.lean#L79)), where $q_0$ is the
window-screening exponent. Local clock diagnostics (speed bounds for all coin
realizations, relative coordinate separation under correlated direct swaps,
avoidance of finitely many deleted particles, and backward entry probabilities)
are checked on a fixed-size auxiliary torus independent of $L$.

Conditioned on a fixed positive-weight (locally routed) closed routing film
$z$, the microscopic within-site wirings $\pi$ at distinct microsteps are
independent uniform permutations. Every eligible isolated positive-delay
two-hop round trip on the trial calendar is registered globally
([`Book.contacts`](../Mott/Launch.lean#L90)); straightening the microscopic
wiring $\pi$ and attaching an independent fair coin $c_i \in \lbrace 0, 1 \rbrace$
acting at the launch microstep (toggling the two incoming slots arriving at $y$)
leaves the exact conditional distribution of the physical permutation invariant
([`Book.align_law`](../Mott/Align.lean#L77)). Conditioning further on both the
film $z$ and the straightened residual wiring $\pi$ retains all unregistered
moves in fixed residual cut permutations
([`Book.turn_layers`](../Mott/Overlay.lean#L95)) and compresses the period into
an ordered feedback switch circuit whose first-return permutation on the
initial cut reproduces the physical permutation identically
([`Blocks.ordered`](../Mott/Readout.lean#L35),
[`Book.board_section`](../Mott/System.lean#L77),
[`Book.board_turn`](../Mott/Lap.lean#L41)). Crucially, a single realization of
the fair coins governs the entire circuit across arbitrarily many iterations of
the permutation, with conditional independence invoked only between observables
depending on disjoint sets of registered coins
([`Book.realization`](../Mott/Realization.lean#L79)).

---

## 5. Simultaneous exit bounds, pin induction, and 3D spatial energy

### 5.1. Fourth-power simultaneous exit inequality

For a finite binary switch circuit with feedback, a strictly positive
normalized product coin law, fixed-input transposition flips, and a pin set
$P$, follow each pin $j \in P$ forward until its first strictly positive hit of
$P$ (`hitsExit`), allowing return to $j$ itself. Assign each pin $j \in P$ an
individual exit predicate $B(j, \cdot)$, with marginal success probability
$p_j$ and simultaneous success probability $\mu$. As shown by a two-wire fair
switch where each wire requires returning to itself ($\mu = 1/2 > 1/4 = p_1 p_2$,
verified in [`scripts/finite_checks.py`](../scripts/finite_checks.py)), the
exponent $1$ fails for input-dependent exit sets. Instead,
[`Switches.joint`](../Mott/Switches.lean#L73) and
[`joint_exits`](../Mott/Exit.lean#L62) prove

$$
\mu^4 \le \prod_{j \in P} p_j.
$$

Because each switch can be traversed by at most two distinct arcs and flipping
a switch leaves its user set $R(i, x)$ fixed (and leaves every exit fixed
whenever $\lvert R(i, x) \rvert \le 1$), reveal switches sequentially from
$S \cup \lbrace i \rbrace$ to $S$, letting $G$ indicate simultaneous acceptance
and $M_S = \mathbb{E}_S[G]$ denote the conditional joint probability averaging
over the unrevealed switches in $S$. Writing $q_1$ for the conditional
probability after revealing switch $i$, $q_0$ for the conditional probability
before revealing switch $i$, and $U_i$ for the unused-slot average

$$
q_1 = M_S(x),
\qquad
q_0 = M_{S \cup \lbrace i \rbrace}(x) = \mathbb{E}_{\lbrace i \rbrace}[q_1],
\qquad
U_i = \mathbb{E}_S\bigl[(2 - \lvert R(i, \cdot) \rvert) G\bigr]
  \in \bigl[0, 2 \min(q_1, q_0)\bigr]
$$

(where $U_i$ is independent of bit $i$), the elementary inequality

$$
\left(2 + \frac{U_i}{q_0}\right)(q_1 - q_0)
  \le (2 q_1 + U_i) \log\frac{q_1}{q_0}
$$

has zero expectation over bit $i$ on the left-hand side and proves that, with
$W_j$ denoting the conditional marginal acceptance probability of pin $j$ given
the switches outside $S$ (handling zero-probability terms by convention in
[`EntropyScalar.lean`](../Mott/EntropyScalar.lean#L61)), the information
functional

$$
\Phi(S, W) = \mathbb{E}\!\left[
  G \left(\sum_{j \in P} \log W_j - (\lvert P \rvert - 4)\log M_S\right)
\right]
$$

is monotonically nondecreasing from
$-(\lvert P \rvert - 4)\mu\log\mu$ at $S = \mathcal{I}$ to
$\sum_{j \in P} \mathbb{E}[G \log W_j^{(\varnothing)}]$ at $S = \varnothing$
([`Reading.ratio_ineq`](../Mott/Reading.lean#L75),
[`Reading.info_mono`](../Mott/Reveal.lean#L97)), after which
$\log y \le y - 1$ finishes the bound. Splitting $P = E \cup T$
($E \cap T = \varnothing$) and applying AM–GM shows that if the expected number
of pins in $T$ whose next hit lies in $T$ is at most $\lvert T \rvert \varepsilon^4$,
then the probability that all cycles touching $T$ avoid $E$ is at most
$\varepsilon^{\lvert T \rvert}$ ([`Switches.avoid`](../Mott/Switches.lean#L119)).

### 5.2. Conditioned one-point flux and maximum principle

Expose both the trajectories inspected by a stopping rule and all cycles
avoiding the pin set $P$ under the disjoint-input circuit hypotheses (`Gate`,
`Built`), and work on the conditional probability space sharing
this revealed snapshot (so every unrevealed switch $i \notin F(x)$ has both
inputs $a_i, b_i$ on pinned cycles). Let $u$ and $v$ denote the conditional
probabilities at wire inputs and outputs of lying on a forward arc originating
from $T$. For any unrevealed switch with swap probability $p_i$, inputs
$(a_i, b_i)$, and outputs $(a_i', b_i')$, flipping the switch preserves the
product of the revealed-snapshot indicator with the arc-ownership difference
(since whenever that difference is nonzero, the two arcs belong to distinct
pins and swapping their continuations preserves all unpinned cycles and
revealed switches; [`Switches.Snapshot.distinct`](../Mott/Exposure.lean#L77)).
Without assuming independence across conditioned switches, this yields the
exact linear update

$$
v(a_i') = u(a_i) - p_i \bigl(u(a_i) - u(b_i)\bigr),
\qquad
v(b_i') = u(b_i) + p_i \bigl(u(a_i) - u(b_i)\bigr)
$$

([`Switches.Snapshot.average`](../Mott/PinFlux.lean#L87)). Summing the
resulting squared-norm drop $2 p_i (1 - p_i) (u(a_i) - u(b_i))^2$ over all free
switches yields total dissipation $\lvert T \rvert - \sum_{j \in P} v(j)^2$
([`Switches.Snapshot.drop_sum`](../Mott/FluxEnergy.lean#L62),
[`Switches.Snapshot.diff_sum`](../Mott/FluxEnergy.lean#L87),
[`Switches.Snapshot.energy`](../Mott/FluxEnergy.lean#L107)), and backward
propagation of maxima from any positive arrival point $z$ extracts a path of
possible switch transitions (without intermediate hits of $P$) from an
injection pin $k \in T$ preserving input flux at least $v(z)$
([`Switches.Snapshot.high`](../Mott/HighPath.lean#L33)).

### 5.3. Multiscale 3D spatial energy, pin induction, and short-arc bounds

Divide one compressed turn into $J$ rows and run a backward search from each
test point in $T$ until entering the interior of its box or hitting the row
cap $C_{\mathrm{lim}}$ (where each row contains $N + 1$ compressed steps);
stopping coins remain invariant on revelation, and
early stops produce one surviving high-flux point on each of $S$ preceding cuts
([`Current.peak`](../Mott/Peak.lean#L52)). Charging switch dissipation to the
two participating particles and pulling back to row starts gives total squared
cost at most $2 \lvert T \rvert$. Inside boxes with few deleted particles,
short detours along coordinate planes bound neighboring flux differences.

Organize space into a hierarchy of cubes with branching factor $b$ in which
every accepted parent loses at most two children. Across two adjacent boxes of
squared cost at most $E_{\mathrm{box}}$, averaging along face-orthogonal lines
(using a coarse diameter estimate only on the at most four blocked lines)
bounds the difference of box averages by $142 \sqrt{E_{\mathrm{box}} / b}$.
Choosing $(142 \sigma)^2 \le b$ bounds the squared sum over any sample of size
at most $K_{\mathrm{sp}} 2^{n_{\ast}}$ with multiplicity at most
$K_{\mathrm{sp}} (\sigma^2 / 4)^k$ at height $k$ (where each successful point
produces at least $S$ high rows) against a zero-valued absorbing box
([`BoxGrid.Sparse.energy`](../Mott/Packing.lean#L63),
[`Atlas.Ground.high`](../Mott/HighRows.lean#L46)):

$$
S \sum_{j \text{ successful}} v_j^2 \le 2 \thinspace C_{\mathrm{sp}} K_{\mathrm{sp}} \lvert T \rvert.
$$

Intersecting the binary failure trees for history screening and coin screening
guarantees at most two missing children per accepted parent; a failure tree of
height $k$ requires $2^k$ leaves, from which modulo-8 coordinate splitting
extracts a separated subset of density at least $1 / 512$. Applying the
inductive hypothesis only when enlarging $E$ to $E \cup T$ gives mean return
fraction at most $\varepsilon^5 + \varepsilon^6 + 9 \varepsilon^{15} \le \varepsilon^4$,
closing the pin-avoidance induction
([`Atlas.Trial.returns`](../Mott/ProbeMean.lean#L37),
[`Atlas.cutoff_bootstrap`](../Mott/ProbeMean.lean#L55),
[`Atlas.Season.avoid`](../Mott/Avoidance.lean#L43)).

Two nested absorbing sets are chosen from the history prior to the coins: a
sparse reservoir $E_-$ consisting of all sites and cuts in the leaves of a
selected binary tree inside a box of height $n_{\ast}$ with
$\lvert E_- \rvert \le J H^3 2^{n_{\ast}}$ (which may be empty on bad
realizations), and the full box $E_+$ of height
$n_{\ast}$ with $\lvert E_+ \rvert \le J H^3 b^{3 n_{\ast}}$. To bound
short-arc escape probabilities to distant boxes at lifted sup-distance exceeding
$4 H b^k (m_{\ast} + 1)$, a single injection with positive terminal flux
$h_{\ast}$ produces a high-flux path of possible switch transitions whose
compressed jumps across safe boundaries are restored to physical
nearest-neighbor steps ([`Atlas.Fence.trail`](../Mott/Fence.lean#L49)). Testing
55 concentric distance shells around 27 nearby parents (which lose at most $2$
children each) forces at least $m_{\ast}$ separated high-flux points with
$m_{\ast} h_{\ast}^2 \le 2 C_{\mathrm{sp}}$
([`Atlas.Ground.radial`](../Mott/Radial.lean#L49)). Because one physical turn
has compressed length $D_{\ast}$ independent of the microstep refinement $n$,
the backward preimage of $E_+$ within $t D_{\ast}$ compressed steps has size at
most $(t D_{\ast} + 1) \lvert E_+ \rvert$, yielding the uniform short-arc
bound ([`Atlas.Season.brief`](../Mott/Brief.lean#L44),
[`Atlas.Season.quick`](../Mott/Brief.lean#L68)).

---

## 6. Local swap comparisons and stratified reservoir extraction

### 6.1. Cycle-count drift and commuting physical path insertions

For a permutation $f$, let $N_t(f)$ be the number of cycles of length strictly
greater than $t$, which satisfies $0 \le N_t \le V / (t + 1)$. Letting $I_i$
indicate that label $i$ lies on a long cycle and $i \sim j$ indicate same-cycle
membership, transposing the successors of $i$ and $j$ changes $N_t$ by
$2 I_i \mathbf{1}_{i \sim j} - I_i I_j$ up to an error bounded by twice the sum
of four boundary indicators: $i$ or $j$ having cycle length in $(t/2, t]$, or
$i$ and $j$ lying within $t$ forward steps of each other in either direction
([`relation_error`](../Mott/BalanceRule.lean#L63)).

Inside each of $N_{\mathrm{box}}$ pairwise disjoint macroboxes $D_\iota$, pick
two sites $x_\iota, y_\iota$ connected by a path of length at most $A$ within
$D_\iota$, and expose the first $T_{\mathrm{open}} = A c_{\ast}$ microsteps of
the routing matrix ([`opening_unit`](../Mott/Opening.lean#L55),
[`actual_tips`](../Mott/Opening.lean#L72)). Whenever
$x_\iota \ne y_\iota$ and both sites are singly occupied at the cut, both
particles remain stationary throughout the $T_{\mathrm{open}}$ opening
microsteps, and the time-integrated occupancy load in $D_\iota$ during the
opening window is at most $1$ (with $\delta T_{\mathrm{open}} \lvert D_\iota \rvert \le 1$
and $c_{\ast} \delta r \le 1$),
we average over the normalized menu of all region-constrained
endpoint-exchanging tracks of $A c_{\ast}$ microsteps inside $D_\iota$ while
right-multiplying the cut permutation by their transposition; the subfamily of
short time-slotted bidirectional paths of length at most $A$ yields a menu
normalization of at least $(c_{\ast} \delta r)^{2 A}$. Averaging over this
normalized menu induces a single deterministic involution $\Phi_\iota$ on
$(u_{\mathrm{init}}, \sigma)$ whose restricted transfer on the expanded
opening histories has Radon–Nikodym reweighting factor bounded by
$\lvert b_\iota \rvert \le H_{\ast} = e^{6} / (c_{\ast} \delta r)^{2 A}$, and
the operators $\Phi_\iota$ on disjoint macroboxes commute
([`Parcel.gate`](../Mott/PhysicalExchange.lean#L20),
[`Parcel.operations`](../Mott/PhysicalExchange.lean#L82),
[`Device.operations`](../Mott/Device.lean#L94)). For weights $W_\iota$ with
$\lvert W_\iota \rvert \le M_W$ where one swap alters at most $m'$ box weights,
setting $Y_\iota = b_\iota W_\iota(\Phi_\iota \xi) - a_\iota W_\iota(\xi)$
gives exact off-diagonal covariances

$$
\mathbb{E}\bigl[Y_\iota Y_{\iota'}\bigr]
  = \mathbb{E}\!\left[
      a_\iota a_{\iota'} \bigl(W_\iota(\Phi_{\iota'} \xi) - W_\iota(\xi)\bigr)
        \bigl(W_{\iota'}(\Phi_\iota \xi) - W_{\iota'}(\xi)\bigr)
    \right]
$$

([`Operations.cross`](../Mott/Transfer.lean#L58)), avoiding any independence
assumption across macroboxes. Controlling the input-window restriction cost via
exponential hop moments ([`hops_mean`](../Mott/TotalHops.lean#L81)) yields the
weighted drift bound [`MeshLaw.swap_drift`](../Mott/SwapDrift.lean#L60).

### 6.2. Two-cutoff local balance and macrobox same-cycle lower bound

For sub-boxes $A, B'$ inside a macrobox $D$, let $\rho_t(A)$ be the fraction of
sites in $A$ that are singly occupied and lie on a cycle longer than $t$, and
let $C_t(A, B')$ be the fraction of independent uniform site pairs in
$A \times B'$ where both sites are singly occupied and share a cycle of length
strictly greater than $t$. Selecting two cutoffs $t_1 \ge t_2 > 0$ from disjoint
candidate bands (each band family of size $W_b$) with expected boundary
occupancy at most $V / W_b$ ([`threshold`](../Mott/Threshold.lean#L44)), we
apply the swap balance error bounds both with unit weight ($m' = 0$) and with
normalized weights $W_\iota = (d_A d_{B'})^{-1}$, where
$d_A = \max\lbrace \rho_{t_2}(A), 1 / z \rbrace$ ($M_W = z^2$, $m' \le 2 t_2$;
[`Bench.Good.plain`](../Mott/LocalBalance.lean#L55),
[`Bench.Good.scaled`](../Mott/LocalBalance.lean#L77)).

Combining the two unweighted balance bounds together with the short-arc error
bound controls $\mathbb{E}[(\rho_{t_1} - \rho_{t_2})^2] \le 4 \eta$
([`Tip.two_levels`](../Mott/SmallMass.lean#L93),
[`Settled.levels`](../Mott/Normalized.lean#L35)). Forming normalized
per-cycle vectors indexed directly by subsets of labels (avoiding global cycle
numbering across realizations) bounds the inner-product change between adjacent
sub-boxes by $\alpha$ whenever $12 z^2 \eta \le \alpha^2$
([`Settled.adjacent`](../Mott/Normalized.lean#L50)). Walking across a macrobox
$D$ of $G_{\mathrm{sub}}$ sub-boxes per side and averaging over a uniform
macrobox index $D$ and all sub-box pairs yields

$$
\mathbb{E}\bigl[C_{t_1}(D, D)\bigr]
  \ge \frac{1}{2} - \frac{\eta}{2} - 16 G_{\mathrm{sub}} \alpha
      - 3\thinspace\mathbb{E}\bigl[1 - \rho_{t_1}(D)\bigr]
  \ge \frac{1}{3}
$$

([`large_mass`](../Mott/Coarse.lean#L106)), once canonical screening bounds
the bad-box fraction, low-density exceptions, and short-arc errors
([`MeshLaw.fraction`](../Mott/Screening.lean#L81),
[`Atlas.Realization.early`](../Mott/Fast.lean#L93),
[`Atlas.Realization.poorly`](../Mott/PoorAverage.lean#L40)). For the screening
step, the grand-to-canonical factor (bounded via the relaxed $O(L^2)$ penalty
in [`MeshSize.project`](../Mott/ProjectedMesh.lean#L67), even though the sharper
$O(\sqrt{V})$ comparison also holds) is paid only once via an exponential moment
over all bad-box subsets, keeping the bad-box expectation linear in the number
of boxes.

### 6.3. Stratified sampling and sparse reservoir counting

Partition each macrobox $D$ into $M_s = 2^{n_{\ast}}$ congruent sub-blocks and
choose one site per sub-block using a **single common uniform offset**. Retain
the subset $T$ of sampled sites that are singly occupied, pass local screening,
and lie outside the leaves of the absorbing reservoir $E_-$ (removing sites
falling inside the reservoir leaves and charging them to the history-averaged
discarded-site fraction $\mathrm{disc}$). This sampling is deterministically
sparse at every scale ([`BoxGrid.sparse_strata`](../Mott/StrataSparse.lean#L55))
while preserving $\mathbb{E}[C_{t_1}(D, D)]$ up to $2\thinspace\mathrm{disc}$
as a lower bound on the sampled pair fraction by Jensen's inequality
([`Tip.cross_mix`](../Mott/Samplers.lean#L23),
[`Strata.lower`](../Mott/Strata.lean#L80)). On $T$, let $R_T$ count pins in
$T$ whose next hit of $E_- \cup T$ lies in $T$. Mapping every non-returning
test point injectively to its next hit in $E_-$ within each cycle yields

$$
\sum_{i, j \in T} \mathbf{1}_{i \sim j}
  \le M_s R_T + \sum_{e \in E_-} \sum_{j \in T} \mathbf{1}_{e \sim j}
$$

([`reservoir_count`](../Mott/Reservoir.lean#L66)). By the pin-avoidance bound,
the expected return count satisfies $\mathbb{E}[R_T] \le M_s \varepsilon^4$
([`Atlas.Realization.sample_return`](../Mott/Extract.lean#L81)). Because the
macrobox covering covers a fraction at least $1 / c_{\mathrm{cov}}$ of the
torus volume injectively, each initial-cut particle enters the sampled test set
$T \subseteq \mathrm{im}(\mathrm{sectionAt}(0, 0))$ with marginal probability
at most $c_{\mathrm{cov}} M_s / V$; since the cut permutation $\sigma$ is the
first-return map on the initial cut, each extended-port cycle meets the initial
cut in at most $V \lambda_{\max}(\sigma)$ points, so each $e \in E_-$ meets at
most $c_{\mathrm{cov}} M_s \lambda_{\max}(\sigma)$ sampled particles on average
([`Atlas.Panel.meetings_le`](../Mott/Gather.lean#L43)). Using
$\lvert E_- \rvert \le J H^3 M_s$, $\varepsilon^4 + 2\thinspace\mathrm{disc} \le 1/8$,
and dividing by $M_s^2$ gives

$$
\frac{1}{3}
  \le \mathbb{E}\bigl[C_{t_1}(D, D)\bigr]
  \le \varepsilon^4 + 2\thinspace\mathrm{disc}
      + c_{\mathrm{cov}} J H^3 \thinspace \mathbb{E}\bigl[\lambda_{\max}\bigr]
  \le \frac{1}{8} + c_{\mathrm{cov}} J H^3 \thinspace \mathbb{E}\bigl[\lambda_{\max}\bigr],
$$

whence $a_0 = 1 / (8 c_{\mathrm{cov}} J H^3) > 0$ satisfies
$a_0^2 \le (\mathbb{E}[\lambda_{\max}])^2 \le \mathbb{E}[\mathrm{pair}(f)] + 1 / V$
([`pair_from_meetings`](../Mott/StrataGain.lean#L58),
[`Atlas.Panel.gain`](../Mott/PanelGain.lean#L34)).

---

## 7. Unified parameter schedule and order of limits

All numerical inequalities across §§2–6 are closed simultaneously in a strict
dependency order without tuning any scale to a subsequence of side lengths:

1. **Dimensionless spatial branching.** We fix $g = 4096$, $b = 2^g$, and
   $\sigma = 2^{2040}$, satisfying $g \ge 4096$, $\sigma^2 \ge 8$, and
   $(142 \sigma)^2 \le b = 2^{16} \sigma^2$
   ([`Atlas.radix_exists`](../Mott/Radix.lean#L49)).
2. **Fixed real exchange time $s \ge s_0$.** For every sufficiently large real
   $s$, we bracket $Z_0^{100000} \le s \le Z_0^{100001}$ with $Z_0 = 2^\tau$
   ([`Schedule.scale_time`](../Mott/RowCount.lean#L27),
   [`Schedule.sizing`](../Mott/Sizing.lean#L44)), and set
   $H = Z_0^{100010 g}$, $\varepsilon = 1 / Z_0$,
   $C_{\mathrm{lim}} = Z_0^{66000}$, $S = Z_0^{16}$, $R = \tau^{20}$,
   $J = \lceil s / R \rceil$, $Q = J R \in [s, 2 s]$, and $q_0 = 8194 \tau$.
3. **Weak-hopping radius $r_0(s)$.** Applying
   [`timing_interval`](../Mott/TimeChoice.lean#L51) to $Q$, $q_0$, and the local
   volume $(3 H)^3$ yields a single positive radius $r_0(s)$ on which both the
   clock/screening estimates and the charge-decay bounds hold simultaneously.
   For any fixed $0 < r \le r_0(s)$, the period $B = s / (2 r^2)$ is partitioned
   into $m + 1 = Q (b_{\mathrm{blk}} + 2 d_{\mathrm{cut}})$ layers of width
   $w \in [512, 1024]$, fixing the interior trial count $b_{\mathrm{blk}}$ per
   block and yielding compressed turn length $D_{\ast} = Q b_{\mathrm{blk}}$
   independent of $L$ and $n$
   ([`Schedule.Sizing.outlook`](../Mott/ClockOutlook.lean#L47)).
4. **All sufficiently large integers $L$.** We select $z = b^u$ satisfying
   $2^{z^{208}} \le L$ and $L^{12} \le 2^{z^{210}}$, and choose the top depth
   $d$ so that $6 H b^d \le L \le 6 b H b^d$, giving a fixed covering constant
   $c_{\mathrm{cov}} = (6 b)^3$ valid for every sufficiently large integer $L$
   ([`Atlas.choose_level`](../Mott/Brackets.lean#L30),
   [`Atlas.choose_depth`](../Mott/Brackets.lean#L51)). The macrobox, sub-box,
   stratum, and distance-search heights are set to $212 u$, $204 u$, $142 u$,
   and $90 u$, with radial shell count $m_{\ast} = z^{76}$ and tolerance
   $\delta_{\mathrm{rad}} = z^{-36}$, giving $G_{\mathrm{sub}} = z^8$,
   $n_{\ast} = 210 g u$, $M_s = (z^{70})^3 = 2^{n_{\ast}}$, $\eta = z^{-24}$,
   and $\alpha = z^{-10}$
   ([`Atlas.Climb.quality`](../Mott/Quality.lean#L91)).
5. **Fixed-volume microstep refinement.** Once $\delta \le z^{-1024}$, setting
   $c_{\ast} = \lceil z^{-1024} / \delta \rceil$
   ([`InsertTime.slots`](../Mott/InsertionTime.lean#L30)) with
   $A = 6 H z^{204}$ gives $H_{\ast} \le X = 2^{z^{206}}$ uniformly in $\delta$.
   Using $W_b = z^{60}$ candidate cutoff bands with
   $V / t_1 \le 2^{z^{71}}$, $2^{z^{160}} \le V / t_2 \le X$, and
   $t_1 / V \le 2^{-z^{70}}$, the macrobox count $N_{\mathrm{box}} \ge X^8$
   absorbs both $H_{\ast}$ and the scaled cross-term
   $(V / t_1)^2 t_2 / N_{\mathrm{box}}$
   ([`Atlas.Cuts.select`](../Mott/ChooseCuts.lean#L74),
   [`Atlas.Climb.measurements`](../Mott/ScaleValues.lean#L54)).
6. **Limits and assembly.** At each fixed large $L$ and fine mesh $n$,
   [`Atlas.Measurements.finite`](../Mott/Measurements.lean#L58) and
   [`MeshLaw.center_pair`](../Mott/PanelGain.lean#L57) remove the centering
   shift $h$; [`Extent.continuous`](../Mott/Extent.lean#L57) sends $n \to \infty$
   at fixed $L$ to yield $a_0^2 \le P_{2,L} + 1 / L^3$ with
   $a_0 = 1 / (8 c_{\mathrm{cov}} J H^3) > 0$. For all sufficiently large
   integers $L$ satisfying the Stage 4–5 scale thresholds and
   $1 / L^3 < a_0^2 / 2$, every such integer $L$ satisfies
   $P_{2,L} \ge a_0^2 / 2$, so
   [`positive_pair_limit`](../Mott/Gain.lean#L81),
   [`Extent.infinite`](../Mott/Extent.lean#L68),
   [`Atlas.Base.macroscopic`](../Mott/Growth.lean#L66),
   [`Schedule.Sizing.interval`](../Mott/Separation.lean#L23), and
   [`Schedule.complete`](../Mott/Separation.lean#L38) combine with the charge
   bounds to establish [`Mott.separation3D`](../Solution.lean#L168) and
   [`Mott.one_body_bound`](../Solution.lean#L185).
