# Macroscopic Permutation Cycles Without Superfluidity in the Three-Dimensional Bose–Hubbard Model

Consider the standard single-component, single-orbital Bose–Hubbard model on the
periodic three-dimensional cubic torus $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^3$
($L \ge 3$, volume $V = L^3$) in the canonical ensemble at unit filling
($N = V$ particles, with no occupation cutoff and no external bath). Counting
each undirected nearest-neighbor bond once, the microscopic Hamiltonian is

$$
H_{\mathrm{phys}}
  = -t \sum_{\langle x, y \rangle} \bigl(b_x^\dagger b_y + b_y^\dagger b_x\bigr)
    + \frac{U}{2} \sum_{x \in \Lambda_L} n_x (n_x - 1),
\qquad U > 0.
$$

At a fixed positive temperature, track the labelled bosons over one
imaginary-time period $[0, \beta]$ and close their trajectories by matching the
final configuration to a permutation of the initial labels. When the hopping
ratio $r = t / U$ is small and the temperature lies sufficiently below the
virtual two-hop superexchange scale $2 t^2 / U$, charge transport and label
exchange decouple: on-site repulsion $U$ exponentially suppresses open
single-particle propagation and net torus winding $W_i$, whereas charge-neutral
two-hop round trips $x \to y \to x$ (at the perturbative two-hop exchange scale
$2 t^2 / U$ per undirected bond) permute real-particle labels and drive
three-dimensional cycle percolation. This formalization proves that in this deep strong-coupling
unit-filling regime, **macroscopic real-particle permutation cycles coexist with
exponentially decaying single-particle correlations, vanishing condensate
fraction, and exponentially small equilibrium superfluid stiffness in the exact
same canonical Gibbs state**.

Write $r = t / U$ for the hopping ratio and $s = 2 \beta t^2 / U$ for the
dimensionless superexchange time, so that the inverse temperature is
$\beta = s / (2 U r^2)$ (and $B = \beta U = s / (2 r^2)$ is the dimensionless
inverse temperature in units of $U$). There exists a finite threshold $s_0 > 0$
such that for **every** fixed real number $s \ge s_0$, there exists
$r_0(s) > 0$ such that for **every** fixed $0 < r \le r_0(s)$ and
$\beta = s / (2 U r^2)$, there exist volume-independent constants
$C, c, B_0 > 0$ satisfying, for **all integers** $L \ge 3$,

$$
\begin{aligned}
\lvert G_L(x, y) \rvert = \lvert \langle b_x^\dagger b_y \rangle \rvert
  &\le C e^{-c\thinspace\mathrm{dist}(x, y)} && (x, y \in \Lambda_L), \\
0 \le \Upsilon_{i, L}
  = \frac{L^2}{V} F_{i, L}''(0)
  = \frac{L^2}{\beta V} \mathbb{E}\bigl[W_i^2\bigr]
  &\le C e^{-c L} && (i = 1, 2, 3), \\
\lVert G_L \rVert_{\ell^2 \to \ell^2}
  &\le B_0,
\end{aligned}
$$

while at the **same** fixed parameters $(s, r, \beta)$, along all integer side
lengths $L \to \infty$,

$$
\liminf_{L \to \infty} P_{2, L} > 0,
\qquad
P_{2, L} = \mathbb{E}\!\left[
  \frac{\sum_{\mathcal{C}} \lvert \mathcal{C} \rvert (\lvert \mathcal{C} \rvert - 1)}{V (V - 1)}
\right].
$$

Here $\mathcal{C}$ ranges over the distinct permutation cycles of the $V$
labelled bosons, so $P_{2, L}$ is the probability that two distinct particles
sampled uniformly without replacement lie in the same cycle and the mean tagged
cycle length satisfies
$\mathbb{E}[\mathrm{tag}] = 1 + (V - 1) P_{2, L} = \Omega(L^3)$. Moreover,
$W_i$ is the **total** signed winding summed over all particles across the
torus cut in direction $i$, and
$F_{i, L}(\varphi) = -\beta^{-1} \log Z_{i, L}(\varphi)$ is the total free
energy under a uniform boundary twist of total angle $\varphi$ along axis $i$
(so $\Upsilon_{i, L}$ is the normalized twist free-energy curvature). Together
with the exponential stiffness bound, the volume-uniform operator-norm bound
$\lVert G_L \rVert \le B_0$ implies that both Bose–Einstein condensation
($\lVert G_L \rVert / L^3 \to 0$) and equilibrium superfluidity
($\Upsilon_{i, L} \to 0$) vanish in the thermodynamic limit. The exponential
decay and operator-norm bounds alone hold at **every** fixed $s > 0$ for all
sufficiently small $r > 0$.

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Verification](docs/Verification.md) ·
[Metadata](formalization.yaml) · [Citation](CITATION.cff)

## Verified theorems

The two flagship theorems are the closed, hypothesis-free statements
[`Mott.separation3D`](Challenge.lean#L535) and
[`Mott.one_body_bound`](Challenge.lean#L551). Altogether,
[comparator.json](comparator.json) specifies thirteen theorems in the `Mott`
namespace checked by Lake Comparator. [Challenge.lean](Challenge.lean) imports
only pinned `Mathlib` submodules and places a single intentional `by sorry`
placeholder at each of the thirteen theorem statements.
[Solution.lean](Solution.lean) exposes the proofs from [`Mott/`](Mott/) without
importing `Challenge.lean`, contains no unfinished proofs, and depends solely
on Lean's three standard axioms (`propext`, `Classical.choice`, and
`Quot.sound`).

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`tag_pair`](Challenge.lean#L398) | For any probability distribution on permutations of $N \ge 2$ labels, proves the exact identity $\mathbb{E}[\mathrm{tag}] = 1 + (N - 1)\mathbb{E}[\mathrm{pair}]$. | [Counting](Mott/Counting.lean#L29) |
| [`largest_pair`](Challenge.lean#L402) | For any probability distribution on permutations of $N \ge 2$ labels, bounds the squared expected largest-cycle fraction by $\mathbb{E}[\mathrm{pair}] + 1/N$. | [Counting](Mott/Counting.lean#L76) |
| [`particle_basis`](Challenge.lean#L408) | Establishes the full canonical occupation basis with no cutoff, seam factorials $\prod_x n_x!$, orthonormal column inclusion, the square-root hopping intertwining relation, diagonal number operators, and the identity-trace cardinality formula. | [Solution](Solution.lean#L31) |
| [`canonical_ensemble`](Challenge.lean#L421) | Verifies cubic-torus geometry ($L^3$ sites, $6L^3$ directed bonds, unique bond per nearest-neighbor pair), states placing all $L^3$ particles on a single site, positivity of $Z_L$, the symmetrized labelled trace identity, strict positivity and normalization of the permutation law `prob`, the cycle-sum formula for `pair`, the one-body insertion trace, and the finite-volume cycle bounds. | [Solution](Solution.lean#L46) |
| [`joint_histories`](Challenge.lean#L438) | Constructs a single nonnegative path-integral measure (`mass`) whose marginals recover `prob`, together with an open-insertion measure (`openMass`) summing to $G_L(a, b) \ge 0$ with support bound $\mathrm{dist}(a, b) \le \mathrm{hops}$, trace sum $\sum_a G_L(a, a) = L^3$, and the exact zero-hopping trace including same-site label permutations. | [Solution](Solution.lean#L66) |
| [`equilibrium_response`](Challenge.lean#L453) | Proves exact integer total winding on every positive-mass history ($D_i = L W_i$ and $L \lvert W_i \rvert \le \mathrm{hops}$), Hermiticity of the twisted Hamiltonian, positivity and reality of $Z_L(\varphi)$, the characteristic-function expansion, summability of $W_i^2$, two-sided differentiability $F_{i, L}'(0) = 0$ and $F_{i, L}''(0) = \mathbb{E}[W_i^2] / B$, and equality with `stiffness`. | [Solution](Solution.lean#L84) |
| [`mesh_observables`](Challenge.lean#L471) | Proves fixed-volume convergence as the microstep refinement $n \to \infty$ of the closed discrete-time routing sum (`boardSum`) to $Z_L$, and of the open-insertion and tilted routing sums divided by the closed sum to $G_L(x, y)$ and the moment generating function $\mathbb{E}[e^{a D_i}]$ of the total signed displacement $D_i$ along axis $i$. | [Solution](Solution.lean#L108) |
| [`spacetime_activity`](Challenge.lean#L486) | For $K \ge 1$, $w \ge 512$, $\lvert h \rvert \le 3/8$, and $0 \le r \le \mathrm{rateRadius}(w)$, bounds the unnormalized weight `activity` of all occupation sectors sharing an exact active spacetime support $A$ by $\exp(-(w/32)\lvert A \rvert)$ for both closed and open joins, uniformly in $K$, layer count $m$, microstep refinement $n$, and torus side $L \ge 3$ under real tilt $\lvert a \rvert \le 3$. | [Solution](Solution.lean#L125) |
| [`canonical_projection`](Challenge.lean#L498) | At fixed temperature and weak hopping, for all sufficiently large $L$ and each $(K, n)$ with $K \ge 2$, finds a centering shift $\lvert h \rvert \le 1/8$ leaving the unit-filling canonical sector $D = Z_0$ unchanged while bounding every particle-number sector by $C D$ and the full grand sum `allBoard` by $C \sqrt{L^3} D$, with $C$ independent of $L, K, n$. | [Solution](Solution.lean#L139) |
| [`charge_decay`](Challenge.lean#L510) | For **every** fixed $s > 0$, finds $r_0(s) > 0$ such that for all $0 < r \le r_0(s)$ and all $L \ge 3$, both $\lvert G_L(x, y) \rvert \le C e^{-c\thinspace\mathrm{dist}(x, y)}$ and $0 \le \mathrm{stiffness} \le C e^{-c L}$ hold simultaneously. | [Solution](Solution.lean#L152) |
| [`joint_exits`](Challenge.lean#L521) | Proves the fourth-power simultaneous exit inequality $\mu^4 \le \prod_{j \in P} p_j$ (relating the simultaneous exit probability $\mu$ to the per-pin marginal probabilities $p_j$) for independent binary switches on a finite wiring with possible feedback and arbitrary input-dependent exit predicates $B(j, \cdot)$. | [Exit](Mott/Exit.lean#L62) |
| [`separation3D`](Challenge.lean#L535) | Main theorem: proves the existence of $s_0 > 0$ such that for every fixed $s \ge s_0$, there exists $r_0(s) > 0$ such that for every fixed $0 < r \le r_0(s)$, exponential decay of $G_L$, exponential decay of `stiffness` along every axis, and $\liminf_{L \to \infty} P_{2, L} > 0$ all hold in the same canonical ensemble. | [Solution](Solution.lean#L168) |
| [`one_body_bound`](Challenge.lean#L551) | Over the same parameter range as `separation3D`, proves `AtParameters s r`, a volume-uniform bound $\lVert \mathrm{densityOperator}\; L\; r\; B \rVert \le B_0$ on complex $\ell^2(\Lambda_L)$, and $\lVert \mathrm{densityOperator}\; L\; r\; B \rVert / L^3 \to 0$. | [Solution](Solution.lean#L185) |

## Reading the specification

Lean sets the energy unit to $U = 1$. For any physical on-site repulsion
$U > 0$, setting $t = U r$ and $\beta_{\mathrm{phys}} = s / (2 U r^2)$ gives
$B = \beta_{\mathrm{phys}} U = s / (2 r^2) = \mathrm{beta}\; s\; r$ and
$H_{\mathrm{phys}} = U H$. Consequently, the thermal matrix $e^{-B H}$, the
partition function $Z_L$, the one-body correlation $G_L(x, y)$, the permutation
law `prob`, and the winding distribution are invariant under rescaling $U$,
while the physical free energy and equilibrium stiffness are $U \cdot \mathrm{freeEnergy}$
and $U \cdot \mathrm{stiffness}$, respectively. The physical-unit conversion
of `Mott.separation3D` to arbitrary $U > 0$ (including the two-sided second
derivative of the physical free energy, the common constant $\max(1, U) C$, and
the expanded cycle-sum formula for $P_2$) is checked independently from
`Solution` alone in [`scripts/Units.lean`](scripts/Units.lean).

| Component | Meaning |
| --- | --- |
| [Permutations and cycle statistics](Challenge.lean#L55) | `Wiring N` is `Equiv.Perm (Fin N)` and `orbit σ i` is the equivalence class of `i` under `σ.SameCycle` (including fixed points). `pair σ` sums $\lvert \mathrm{orbit}(\sigma, i) \setminus \lbrace i \rbrace \rvert$ over $i \in \mathrm{Fin}\thinspace N$ and divides by $N (N - 1)$, which equals $\sum_{\mathcal{C}} \lvert \mathcal{C} \rvert (\lvert \mathcal{C} \rvert - 1) / (N (N - 1))$. |
| [Canonical occupation and labelled bases](Challenge.lean#L78) | `Occ S N` consists of all site-occupation functions summing to $N$ with no local cap. `Config S N` records the position of each labelled particle. `boson N a b` is the matrix of $b_b^\dagger b_a$ in the normalized number basis (row index = initial state $u$, column index = final state $v$, entry $\sqrt{u_a v_b}$ when $v = u - \delta_a + \delta_b$), and `inclusion` embeds `Occ S N` isometrically into the symmetric subspace of `Config S N`. |
| [Cubic torus and Hamiltonians](Challenge.lean#L140) | `Site L = Fin 3 → Fin L`, `Edge L = Site L × Fin 3 × Bool` ($6 L^3$ directed nearest-neighbor bonds for $L \ge 3$), and `separation` is the periodic $\ell^1$ graph distance. `H` and `labelledH` are the occupation-basis and labelled-basis Hamiltonians; `G r β x y` applies `boson (L^3) y x` ($b_x^\dagger b_y$) inside the trace, and `prob` normalizes `insertedTrace (labelledThermal L r β) σ` by $(L^3)!\thinspace Z_L$. |
| [Path histories, open insertions, and twist](Challenge.lean#L192) | Shifting the diagonal by $\lambda = B (L^3)^2$ yields a nonnegative matrix exponential series over finite ordered `Word` histories. `mass` defines the closed joint probability law over finite-length histories `History L n` (normalized across all lengths $n \in \mathbb{N}$), while `openMass` inserts one unweighted hop `move (L^3) b a` at the time cut. `twistedH` multiplies each directed hop along axis $i$ by $e^{\mathrm{i} (\varphi / L) \mathrm{step}_i}$, and `stiffness` is $L^2 W_2 / (B L^3)$ (where $W_2 = \mathbb{E}[W_i^2]$), proved equal to $(L^2 / L^3) F''(0)$ with two-sided derivatives (`HasDerivAt`). |
| [Discrete-time routing records](Challenge.lean#L270) | A `Film` partitions the period $B = (m + 1) w$ into $m + 1$ layers of width $w$, each subdivided into $n + 1$ microsteps of size $\delta = w / (n + 1)$, tracking destinations for up to $K$ particles per site. `activity` sums all occupation sectors sharing an exact active spacetime cell set $A$ (cells deviating from motionless single occupancy). |
| [Quantifiers and operator norm](Challenge.lean#L364) | `Separation3D` chooses $s_0 > 0$ first, then quantifies over all real $s \ge s_0$, chooses $r_0(s) > 0$, quantifies over all real $0 < r \le r_0(s)$, fixes $B = \mathrm{beta}\; s\; r$, and asserts volume-uniform constants $C, c > 0$ for all integers $L \ge 3$ together with $0 < \liminf_{L \to \infty} P_{2, L}$. `densityOperator` wraps the complex matrix $(G_L(x, y))_{x, y}$ as a bounded linear operator on `EuclideanSpace ℂ (Site L)`. |

The finite-volume conventions are cross-checked independently in exact integer
and rational arithmetic for the full 27-particle cube ($L = 3$, $N = V = 27$,
$U = 1$) in [`scripts/finite_checks.py`](scripts/finite_checks.py), confirming
$Z(0) = \binom{53}{26} = 973\thinspace 469\thinspace 712\thinspace 824\thinspace 056$,
$P_2(0) = 1/28$ (at zero inverse temperature $B = 0$, from same-site seam
permutations without forcing the identity), the leading nearest-neighbor $G$
coefficient of $B r$ equal to $27/14$, the leading three-hop single-axis
$\mathbb{E}[W_i^2]$ coefficient of $(B r)^3$ equal to $19683 / 406$, the
corresponding leading $\Upsilon_i / U$ coefficient of $B^2 r^3$ equal to
$6561 / 406$, and the two-wire switch counterexample
($\mu = 1/2 > 1/4 = p_0 p_1$), which disproves the exponent-one product bound
for input-dependent exit sets while `Mott.joint_exits` proves the fourth-power
bound $\mu^4 \le \prod_{j \in P} p_j$.

## How the proof works

The proof builds a single canonical measure on discrete-time routing films at
fixed $(s, r, L)$, controls both charge transport and real-particle
permutations on that same measure, and passes first to the continuous-time
limit ($n \to \infty$ at fixed $L$) and then to the thermodynamic limit
($L \to \infty$ along all integers):

1. **Common path expansion and discrete-time routing.**
   Symmetrizing the labelled configuration basis reproduces the exact bosonic
   $\sqrt{u_a v_b}$ hopping amplitudes, the seam factorials $\prod_x n_x!$, the
   positive permutation distribution `prob`, and the open one-body insertion
   trace. Expanding $\exp(\lambda I - B H_{\mathrm{lab}})$ for the
   labelled-basis Hamiltonian $H_{\mathrm{lab}}$ links `prob`, $G_L$, total
   integer winding $W_{i}$, and the two-sided twist curvature
   $F_{i, L}''(0) = \mathbb{E}[W_{i}^2] / B$. A discrete-time routing matrix
   $S(\delta)$ with diagonal penalty
   $D_{h}(u) = \sum_{x} \bigl(\tfrac{1}{2}(u_{x} - 1)^2 - h(u_{x} - 1)\bigr)$
   matches the canonical potential up to a sector-dependent constant vanishing
   at $N = V$; expanding $S(\delta)$ step by step proves fixed-volume
   convergence as $n \to \infty$ to $Z_L$, $G_L$, $\mathbb{E}[e^{a D_i}]$, and
   $P_{2, L}$.
2. **Spacetime activity bounds and canonical projection.**
   Partitioning spacetime into layers of width $w \ge 512$ and declaring a cell
   inactive only when one particle remains motionless throughout the layer with
   no incoming hop, any active cell pays either an on-site energy penalty or a
   small hopping factor $r \le \exp(-w/8 - 3) / 1536$. Summing over all
   occupation sectors yields `spacetime_activity` uniformly in $(K, n, m, L)$
   and real tilts $\lvert a \rvert \le 3$, and decomposes every locally routed
   closed film (in particular every positive-weight closed film) into pairwise
   non-adjacent connected active components. Tuning the auxiliary chemical shift
   $h \in [-1/8, 1/8]$ to zero mean excess charge and comparing adjacent charge
   sectors via insertion and deletion of a full-time stationary vacancy column
   yields `canonical_projection`: writing $Z_q(h)$ for the routing sum with
   excess particle number $q = p - V$, every particle-number sector satisfies
   $Z_q(h) \le C Z_0(0)$ and the grand sum satisfies
   $\sum_q Z_q(h) \le C \sqrt{V} Z_0(0)$, uniformly in $K \ge 2$ and $n$.
3. **Exponential decay of one-body correlations and equilibrium stiffness.**
   For $G_L(x, y)$, keeping only components touching the four endpoint cells at
   the time cut factors out a closed complement whose charge excess is absorbed
   by $Z_q(h) \le C Z_0(0)$ with no volume factor; discrete flux conservation
   forces the kept support to have at least $\mathrm{dist}(x, y)$ active cells,
   giving exponential decay and hence a volume-uniform bound on the $\ell^2$
   operator norm of $G_L$. For the stiffness, any closed component of size less
   than $L$ misses at least one coordinate slice, so its total displacement
   along that axis vanishes and it is invariant under real tilting $a = \pm 3$.
   Components of size at least $L$ have total tilted weight at most $1/2$ for
   large $L$, bounding the tilted-to-untilted ratio uniformly; taking $n \to \infty$
   yields a uniform bound on $\mathbb{E}[e^{\pm 3 L W_i}]$ and hence on
   $e^L \mathbb{E}[W_i^2]$.
4. **Rare two-hop exchanges and conditionally uniform real wiring.**
   At $512 \le w \le 1024$ and sufficiently small $r$, closed active components
   with zero hops (full-time columns), three or more hops, or large support are
   exponentially suppressed, leaving eligible isolated positive-delay
   nearest-neighbor round trips on the trial calendar ($x \to y$ followed by
   $y \to x$) with finite-mesh candidate weight
   $\alpha \in [\tfrac{1}{2} w r^2, 2 w r^2]$
   ([`bellRate_bounds`](Mott/TickRate.lean#L67)), matching the perturbative
   two-hop exchange scale $2 t^2 / U$ per undirected bond. Conditioned on a
   fixed
   occupation-and-destination film, the microscopic within-site wiring is
   uniform at every microstep. Registering each eligible round trip,
   straightening the microscopic wiring, and attaching an independent fair coin
   at the launch microstep preserves the exact conditional law of the physical
   permutation. Conditioning on both the film and the straightened residual
   wiring retains all non-registered moves in fixed residual cut permutations
   and yields a finite feedback switch circuit in which a single realization of
   the coins governs every iterate without resampling.
5. **Switch-circuit exit bounds, pin induction, and 3D spatial energy.**
   For finite binary switch circuits with feedback, a strictly positive
   normalized product coin law, fixed-input transposition flips, and
   input-dependent exit sets $B(j, \cdot)$, an adaptive disclosure inequality
   yields `joint_exits` ($\mu^4 \le \prod_{j \in P} p_j$). Exposing cycles that
   avoid a pin set $P$ and flipping a single unexposed switch preserves the
   product of the exposure indicator with the payoff difference across its two
   inputs, establishing a conditioned one-point harmonic equation and maximum
   principle (yielding paths of possible switch transitions) without resampling.
   Combining backward stopping searches with a hierarchical three-dimensional
   box-averaging energy bound around sparse two-child defect trees closes a
   downward pin-avoidance induction and yields quantitative probability bounds
   suppressing short-arc escapes to distant boxes.
6. **Local path-insertion swap comparisons and stratified reservoir extraction.**
   Within each macrobox, averaging over a normalized menu of region-constrained
   endpoint-exchanging tracks between two distinct singly occupied initial sites
   (with short time-slotted bidirectional paths providing the normalization
   lower bound) and right-multiplying the cut permutation by their
   transposition produces a commuting family of deterministic involutive swap
   operators across macroboxes whose exact off-diagonal covariances avoid
   independence assumptions. Comparing the resulting drift of the long-cycle
   count $N_t$ at two well-separated length cutoffs $t_1 \ge t_2$ forces the
   expected same-cycle fraction inside a typical macrobox to be at least $1/3$.
   Stratified sampling with a common uniform offset across equal sub-blocks
   (removing sites falling in the leaves of the sparse absorbing reservoir)
   preserves this lower bound up to the discarded-site error by Jensen's
   inequality while ensuring deterministic multiscale sparsity; counting
   non-returning pairs against the sparse absorbing reservoir bounds the
   expected largest-cycle fraction $\mathbb{E}[\lambda_{\max}]$ below by a
   volume-independent constant $a_0 > 0$, giving
   $a_0^2 \le (\mathbb{E}[\lambda_{\max}])^2 \le P_{2, L}^{(n)} + 1/L^3$ on the
   discrete-time mesh. Passing to $n \to \infty$ at fixed $L$ yields
   $a_0^2 \le P_{2, L} + 1/L^3$, and then sending $L \to \infty$ along all
   integers yields $\liminf_{L \to \infty} P_{2, L} \ge a_0^2 / 2 > 0$ at the
   exact same fixed parameters $(s, r)$ where `charge_decay` holds.

### Where to find each step

* [`Mott/Occupation.lean`](Mott/Occupation.lean#L62),
  [`Mott/Hops.lean`](Mott/Hops.lean#L137),
  [`Mott/Canonical.lean`](Mott/Canonical.lean#L23),
  [`Mott/Insertion.lean`](Mott/Insertion.lean#L32),
  [`Mott/Winding.lean`](Mott/Winding.lean#L98),
  [`Mott/Character.lean`](Mott/Character.lean#L96),
  [`Mott/Curvature.lean`](Mott/Curvature.lean#L103), and
  [`Mott/Mesh.lean`](Mott/Mesh.lean#L91) establish the occupation-to-label
  intertwining, common path measure, twist curvature, and discrete-time mesh
  limits.
* [`Mott/Board.lean`](Mott/Board.lean#L46),
  [`Mott/Decompose.lean`](Mott/Decompose.lean#L106),
  [`Mott/Toggle.lean`](Mott/Toggle.lean#L124),
  [`Mott/Charge.lean`](Mott/Charge.lean#L58),
  [`Mott/Core.lean`](Mott/Core.lean#L120),
  [`Mott/DistanceFilm.lean`](Mott/DistanceFilm.lean#L77),
  [`Mott/Gauge.lean`](Mott/Gauge.lean#L95),
  [`Mott/Replacement.lean`](Mott/Replacement.lean#L63),
  [`Mott/ChargeDecay.lean`](Mott/ChargeDecay.lean#L39), and
  [`Mott/OneBody.lean`](Mott/OneBody.lean#L19) prove uniform spacetime activity,
  canonical projection, exponential decay of $G_L$ and equilibrium stiffness,
  and the uniform one-body operator-norm bound.
* [`Mott/Thin.lean`](Mott/Thin.lean#L125),
  [`Mott/TimeChoice.lean`](Mott/TimeChoice.lean#L51),
  [`Mott/Align.lean`](Mott/Align.lean#L77),
  [`Mott/Overlay.lean`](Mott/Overlay.lean#L95),
  [`Mott/Readout.lean`](Mott/Readout.lean#L35), and
  [`Mott/System.lean`](Mott/System.lean#L77) extract isolated two-hop exchanges,
  align their fair coins without changing the conditional permutation law, and
  compress the physical time circle.
* [`Mott/Switches.lean`](Mott/Switches.lean#L73),
  [`Mott/PinFlux.lean`](Mott/PinFlux.lean#L87),
  [`Mott/FluxEnergy.lean`](Mott/FluxEnergy.lean#L107),
  [`Mott/Peak.lean`](Mott/Peak.lean#L52),
  [`Mott/Packing.lean`](Mott/Packing.lean#L63),
  [`Mott/ProbeMean.lean`](Mott/ProbeMean.lean#L55),
  [`Mott/Fence.lean`](Mott/Fence.lean#L49), and
  [`Mott/Brief.lean`](Mott/Brief.lean#L44) prove the fourth-power exit bound,
  conditioned flux maximum principle, three-dimensional spatial energy bound,
  pin-avoidance induction, and short-arc suppression.
* [`Mott/PhysicalExchange.lean`](Mott/PhysicalExchange.lean#L82),
  [`Mott/SwapDrift.lean`](Mott/SwapDrift.lean#L60),
  [`Mott/LocalBalance.lean`](Mott/LocalBalance.lean#L55),
  [`Mott/Coarse.lean`](Mott/Coarse.lean#L106),
  [`Mott/Reservoir.lean`](Mott/Reservoir.lean#L66),
  [`Mott/PanelGain.lean`](Mott/PanelGain.lean#L57),
  [`Mott/Extent.lean`](Mott/Extent.lean#L57),
  [`Mott/Growth.lean`](Mott/Growth.lean#L66), and
  [`Mott/Separation.lean`](Mott/Separation.lean#L38) perform the local swap
  comparisons, stratified reservoir bound, scale selection, continuous-time
  limit, and assembly of `Mott.separation3D`.

See [docs/Proof.md](docs/Proof.md) for a complete, self-contained mathematical
guide covering all seven stages of the proof.

## Scope and background

The formalization establishes unconditional existence of the separation regime
for $s \ge s_0$ and $0 < r \le r_0(s)$ with explicit non-optimized scale
choices. Here "Mott" refers to the strong-coupling unit-filling regime
exhibiting exponential decay of single-particle correlations and equilibrium
stiffness; the formalization does not prove a zero-temperature spectral gap.
The following questions also lie outside the scope of this repository:

* **Cycle-winding decomposition and ranked cycle laws:** individual cycle
  windings and their cancellation, existence of $\lim_{L \to \infty} P_{2, L}$,
  ranked cycle-length distributions (such as Poisson–Dirichlet laws), and
  infinite-lattice Palm measures.
* **Phase boundaries and other response functions:** exact critical curves or
  optimal numerical thresholds $(s_0, r_0)$, positive-temperature
  compressibility, optical Drude weights, and extensions to other dimensions or
  non-integer fillings.

Background references consulted for context (none is assumed as an external
dependency):

* **R. P. Feynman (1953)**, *Atomic theory of the λ transition in helium*,
  Phys. Rev. **91**, 1291–1301
  ([DOI](https://doi.org/10.1103/PhysRev.91.1291)): original path-integral
  permutation-cycle formulation of bosonic quantum matter.
* **A. Sütő (1993, 2002)**, *Percolation transition in the Bose gas* and
  *Percolation transition in the Bose gas: II*, J. Phys. A **26**, 4689–4710
  ([DOI](https://doi.org/10.1088/0305-4470/26/18/031)) and **35**, 6995–7002
  ([DOI](https://doi.org/10.1088/0305-4470/35/33/303)): proves equivalence of
  macroscopic permutation cycles and Bose–Einstein condensation in the ideal
  Bose gas.
* **E. L. Pollock and D. M. Ceperley (1987)**, *Path-integral computation of
  superfluid densities*, Phys. Rev. B **36**, 8343–8352
  ([DOI](https://doi.org/10.1103/PhysRevB.36.8343)): winding-number formula
  linking equilibrium superfluid stiffness to total winding variance.
* **D. Ueltschi (2006)**, *Relation between Feynman cycles and off-diagonal
  long-range order*, Phys. Rev. Lett. **97**, 170601
  ([DOI](https://doi.org/10.1103/PhysRevLett.97.170601),
  [arXiv:cond-mat/0604005v3](https://arxiv.org/abs/cond-mat/0604005v3),
  [pp. 3–5](https://arxiv.org/pdf/cond-mat/0604005v3#page=3)): heuristic
  discussion in a three-dimensional low-temperature crystal motivating the
  distinction between macroscopic permutation cycles and off-diagonal
  long-range order.
* **L. Shpani, F. Lingua, W. Wang, and B. Capogrosso-Sansone (2020)**,
  *Permutation cycles of hardcore Bose-Hubbard models on square and Kagome
  lattices*, Phys. Rev. B **101**, 195103
  ([DOI](https://doi.org/10.1103/PhysRevB.101.195103),
  [arXiv:1912.00080v3](https://arxiv.org/abs/1912.00080v3)): quantum Monte
  Carlo study of permutation-cycle distributions in two-dimensional hard-core
  Bose–Hubbard models; no numerical result enters any proof here.
* **I. D’Ambrosio (2026)**, *Bose–Einstein condensation implies static
  superfluidity in the Bose–Hubbard model*
  ([Hexagon 2612.05908v2](https://hexagonmath.org/2612.05908v2), pp. 1–2 and 12):
  proves in the grand canonical ensemble that a positive condensate density
  implies positive static superfluid response. Under uniform twists, the
  per-bond angle $\varepsilon$ relates to our total twist by $\varphi = L \varepsilon$,
  so the superfluid stiffness normalizations agree up to $1/(2t)$. In our
  canonical regime the one-body operator norm is uniformly bounded
  ($\lVert G_L \rVert / L^3 \to 0$), so macroscopic real-particle cycles do not
  replace the condensation hypothesis; both theorems are mutually consistent.
* **OpenAI (2026)**, *Spontaneous magnetization in the quantum Heisenberg
  ferromagnet*
  ([OpenAI Math Release, 24 September 2026](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Spontaneous-magnetization-in-the-quantum-Heisenberg-ferromagnet-September-24-2026/paper.pdf),
  Sections 1.3 and 3–7): methodological background for pin induction, adaptive
  exposure, and multiscale obstacle estimates in the cycle-weighted spin-1/2
  Heisenberg ferromagnet (cycle weight 2).
* **AI agents of the SauersML project (2026)**, *Random stirring has infinite
  cycles from three dimensions on*
  ([GitHub preprint, December 2026, revision `7ca0c05398cc`](https://github.com/SauersML/group-approximation/blob/7ca0c05398cc04ad96a16f78c1e3b675fbd78332/papers/random-stirring/random-stirring.pdf),
  Theorems 1–2 and Proposition 4): studies unweighted random stirring with a
  common exit function across pins; in contrast, `Mott.joint_exits` allows
  input-dependent exit sets using a fourth-power bound.
* **D. Elboim and A. Sly (2024)**, *Infinite cycles in the interchange process
  in five dimensions*
  ([arXiv:2211.17023v3](https://arxiv.org/abs/2211.17023v3)): background on
  infinite cycles in high-dimensional unweighted random interchange.
* **K. Misaki (2026)**, *Absence of infinite and macroscopic cycles in random
  interchange on the square lattice*
  ([Hexagon 2612.06176v2](https://hexagonmath.org/2612.06176v2)): contrasting
  two-dimensional result establishing the absence of infinite and macroscopic
  cycles in fixed-time unweighted random interchange on the square lattice and
  square tori.
* **A. Barp, E. G. Barp, F.-X. Briol, and D. Ueltschi (2015)**, *A numerical
  study of the 3D random interchange and random loop models*, J. Phys. A **48**,
  345002 ([DOI](https://doi.org/10.1088/1751-8113/48/34/345002)): numerical
  context for ranked cycle-length distributions and Poisson–Dirichlet laws in
  three dimensions.

No external theorem or numerical estimate is assumed as an axiom: every formal
theorem above is proved directly in Lean 4 over the pinned Mathlib (the
standalone 27-particle expansion coefficients in
[`scripts/finite_checks.py`](scripts/finite_checks.py) are independent Python
convention checks rather than Lean inputs).

## Verification

Verification requires Lean 4.36.0 and the pinned Mathlib v4.36.0 specified in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json),
together with Git, Bash, `elan`, and Python 3.10 or newer. From the repository
root, fetch the pinned Mathlib cache once and run the single-pass verification
and dual-kernel comparison scripts:

```sh
python3 -B scripts/check.py --manifest
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 PYTHONHASHSEED=0
lake exe cache get
VERIFY_JOBS=2 ./scripts/verify.sh
./scripts/compare.sh
```

The offline command `python3 -B scripts/check.py --manifest` checks the SHA-256
fingerprints of all Lean sources and verification support files against
[docs/verification/sources.sha256](docs/verification/sources.sha256) without
invoking Lean. [`scripts/verify.sh`](scripts/verify.sh) audits package
metadata, the canonical Apache-2.0 license text, pinned dependency checkouts,
`module` headers, file-size and line-count limits, prohibited tokens, and
import-graph reachability; performs a single clean build of `Challenge` and
`Solution` from an empty `.lake/build` directory; checks
[`Axioms.lean`](Axioms.lean), thirteen independently restated theorems in a
fresh namespace, the physical-unit conversion in
[`scripts/Units.lean`](scripts/Units.lean), and the exact 27-particle arithmetic
checks in [`scripts/finite_checks.py`](scripts/finite_checks.py) against
[`docs/finite-checks.out`](docs/finite-checks.out); and executes
[`scripts/Interface.lean`](scripts/Interface.lean) to audit all 6,986 distinct
local kernel declarations in `Solution` and compare all 103 model definitions
body-for-body. [`scripts/compare.sh`](scripts/compare.sh) validates the
committed [comparator.json](comparator.json) (which omits `external_kernels`,
as required for Palomar submission), writes a temporary configuration enabling
`con-ron --jobs=2 --verified`, and runs Lake Comparator so that both `con-ron`
and Lean's default kernel independently accept all thirteen targets. See
[docs/Verification.md](docs/Verification.md) for measured timings, memory
usage, platform details, and `PalomarSubmission` static-check records.

## Provenance, licensing, and Palomar preflight

This standalone Lean 4.36.0 repository is authored and maintained by Kou Misaki
(Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066))
and released under the [Apache License 2.0](LICENSE). Under the author's
research direction and specification review, OpenAI Codex designed and
implemented the Lean proofs, verification scripts, and documentation. The local
interface diagnostic script and comparator wrapper were adapted from the
author's companion Apache-2.0 repositories
[`kitaev-gap-lean`](https://github.com/takkyu2/kitaev-gap-lean) and
[`square-interchange-lean`](https://github.com/takkyu2/square-interchange-lean),
with no proof modules shared or imported. The checks recorded here constitute a
local self-assessment rather than independent peer review.

Citation metadata is provided in [CITATION.cff](CITATION.cff), and
[formalization.yaml](formalization.yaml) follows Palomar's v0.4 layout (written
in the JSON subset of YAML so both YAML parsers and `scripts/check.py` read it
directly). The manual GitHub Actions workflow
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml)
invokes `PalomarRegistry/PalomarSubmission` on `palomar-standard-v1` to run a
mechanical preflight check prior to registry submission (which requires the
repository to be public).
