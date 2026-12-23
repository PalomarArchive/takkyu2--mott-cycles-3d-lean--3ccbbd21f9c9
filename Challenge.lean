module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Nat.Dist
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Bilinear

public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecificLimits.Basic

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Real particles on the cubic torus
The energy unit is U. The initial configuration is the row index.
All occupations summing to L³ occur. -/

@[expose] public section
noncomputable section

open Classical Finset Equiv

namespace Mott

abbrev Wiring (N : ℕ) := Perm (Fin N)

variable {N : ℕ}

/-- The orbit of one real label, including fixed points. -/
def orbit (σ : Wiring N) (i : Fin N) : Finset (Fin N) :=
  univ.filter (σ.SameCycle i)

/-- Mean length seen by a uniform tag, for one permutation. -/
def tag (σ : Wiring N) : ℝ :=
  (∑ i, ((orbit σ i).card : ℝ)) / N

/-- Same-cycle probability with ordered sampling without replacement. -/
def pair (σ : Wiring N) : ℝ :=
  (∑ i, (((orbit σ i).erase i).card : ℝ)) / (N * ((N : ℝ) - 1))

def largest (σ : Wiring N) : ℝ :=
  (↑(univ.sup fun i => (orbit σ i).card) : ℝ) / N

def average (p : Wiring N → ℝ) (f : Wiring N → ℝ) : ℝ := ∑ σ, p σ * f σ

open Matrix NormedSpace

section Basis
abbrev Config (S : Type) (N : ℕ) := Fin N → S

/-- All occupations with canonical total N. -/
def Occ (S : Type) [Fintype S] (N : ℕ) := {n : S → ℕ // ∑ a, n a = N}

variable {S : Type} [Fintype S] {N : ℕ}

def number (u : Occ S N) (a : S) : ℕ := u.1 a

theorem number_sum (u : Occ S N) : ∑ a, number u a = N := u.2

theorem number_le (u : Occ S N) (a : S) : number u a ≤ N :=
  (single_le_sum (f := number u) (fun _ _ => Nat.zero_le _) (mem_univ a)).trans_eq (number_sum u)

@[ext] theorem occ_ext {u v : Occ S N} (h : ∀ a, number u a = number v a) :
    u = v := Subtype.ext (funext h)

instance occFintype : Fintype (Occ S N) :=
  Fintype.ofInjective (fun u a => (⟨number u a, Nat.lt_succ_of_le (number_le u a)⟩ : Fin (N+1)))
    (fun _ _ h => occ_ext fun a => congrArg Fin.val (congrFun h a))

instance occDecidableEq : DecidableEq (Occ S N) := Classical.typeDecidableEq _

/-- Number of ways to order indistinguishable particles at each occupied site. -/
def seamFactor (u : Occ S N) : ℕ := ∏ a, Nat.factorial (number u a)

variable [DecidableEq S]

def occupation (x : Config S N) : Occ S N :=
  ⟨fun a => Fintype.card {i // x i = a}, by
    rw [← Fintype.card_sigma, Fintype.card_congr (sigmaFiberEquiv x), Fintype.card_fin]⟩

/-- A seam is a bijection of actual labels, preserving their positions at the cut. -/
abbrev Seam (x y : Config S N) := {σ : Wiring N // x ∘ σ = y}

/-- The labelled representatives of one canonical occupation. -/
def labels (u : Occ S N) : Finset (Config S N) := univ.filter (fun x => occupation x = u)

/-- The occupation change for one hop. The weight will vanish for an empty source. -/
def Moves {S : Type} [Fintype S] [DecidableEq S] {N : ℕ} (a b : S) (u v : Occ S N) : Prop :=
  ∀ z, number v z + (if a = z then 1 else 0) = number u z + (if b = z then 1 else 0)

/-- A matrix element of b†_b b_a, with normalized number states. -/
def boson (N : ℕ) (a b : S) : Matrix (Occ S N) (Occ S N) ℝ :=
  .of fun u v => if Moves a b u v then Real.sqrt (number u a * (number v b : ℝ)) else 0

/-- On labelled configurations the hop is the sum over actual particles. -/
def move (N : ℕ) (a b : S) : Matrix (Config S N) (Config S N) ℝ :=
  .of fun x y => ∑ i, if x i = a ∧ Function.update x i b = y then 1 else 0

/-- Column-normalized orbit vectors. -/
def inclusion (S : Type) [Fintype S] [DecidableEq S] (N : ℕ) :
    Matrix (Config S N) (Occ S N) ℝ :=
  .of fun x u => if occupation x = u then (Real.sqrt (labels u).card)⁻¹ else 0

/-- A trace closed by the permutation σ. Configurations may coincide at the cut. -/
def insertedTrace {S : Type} [Fintype S] {N : ℕ}
    (K : Matrix (Config S N) (Config S N) ℝ) (σ : Wiring N) : ℝ :=
  ∑ x, K x (x ∘ σ)
end Basis

abbrev Axis := Fin 3
abbrev Site (L : ℕ) := Axis → Fin L
abbrev Edge (L : ℕ) := Site L × Axis × Bool
abbrev States (L : ℕ) := Occ (Site L) (L ^ 3)
abbrev Named (L : ℕ) := Config (Site L) (L ^ 3)

variable {L : ℕ}

def ahead (x : Site L) (i : Axis) : Site L := Function.update x i (finRotate L (x i))

def src (e : Edge L) : Site L := if e.2.2 then e.1 else ahead e.1 e.2.1

def dst (e : Edge L) : Site L := if e.2.2 then ahead e.1 e.2.1 else e.1

def step (e : Edge L) (i : Axis) : ℤ :=
  if e.2.1 = i then (if e.2.2 then 1 else -1) else 0

def separation (x y : Site L) : ℕ :=
  ∑ i, min (Nat.dist (x i).val (y i).val) (L - Nat.dist (x i).val (y i).val)

def potential {S : Type} [Fintype S] {N : ℕ} (u : Occ S N) : ℝ :=
  ∑ a, (number u a : ℝ) * ((number u a : ℝ) - 1) / 2

def H (L : ℕ) (r : ℝ) : Matrix (States L) (States L) ℝ :=
  diagonal potential - r • ∑ e : Edge L, boson (L ^ 3) (src e) (dst e)

def labelledH (L : ℕ) (r : ℝ) : Matrix (Named L) (Named L) ℝ :=
  diagonal (fun x => potential (occupation x)) -
    r • ∑ e : Edge L, move (L ^ 3) (src e) (dst e)

def thermal (L : ℕ) (r β : ℝ) : Matrix (States L) (States L) ℝ := exp (-β • H L r)

def labelledThermal (L : ℕ) (r β : ℝ) : Matrix (Named L) (Named L) ℝ :=
  exp (-β • labelledH L r)

def Z (L : ℕ) (r β : ℝ) : ℝ := trace (thermal L r β)

/-- G(x,y) = ⟨b†_x b_y⟩. -/
def G (r β : ℝ) (x y : Site L) : ℝ :=
  trace (thermal L r β * boson (L ^ 3) y x) / Z L r β

def prob (L : ℕ) (r β : ℝ) (σ : Wiring (L ^ 3)) : ℝ :=
  insertedTrace (labelledThermal L r β) σ / (Nat.factorial (L ^ 3) * Z L r β)

def P₂ (L : ℕ) (r β : ℝ) : ℝ := average (prob L r β) pair

def beta (s r : ℝ) : ℝ := s / (2 * r ^ 2)

def offset (L : ℕ) (β : ℝ) : ℝ := β * ((L ^ 3 : ℕ) : ℝ) ^ 2

def stay (β : ℝ) (x : Named L) : ℝ := offset L β - β * potential (occupation x)

abbrev Event (L : ℕ) := Option (Edge L × Fin (L ^ 3))
abbrev Word (L n : ℕ) := Fin n → Event L
abbrev History (L n : ℕ) := Wiring (L ^ 3) × Named L × Word L n

section WordData
variable {n : ℕ}

def advance (x : Named L) (e : Event L) : Named L :=
  e.elim x fun p => Function.update x p.2 (dst p.1)

def rate (r β : ℝ) (x : Named L) (e : Event L) : ℝ :=
  e.elim (stay β x) fun p => if x p.2 = src p.1 then β * r else 0

def finish (x : Named L) (w : Word L n) : Named L := (List.ofFn w).foldl advance x

def weight (r β : ℝ) (x : Named L) (w : Word L n) : ℝ :=
  (List.ofFn w).foldr
    (fun e f y => rate r β y e * f (advance y e)) (fun _ => (1 : ℝ)) x

/-- Positive weights before normalization. The factor 1/n! integrates the ordered times. -/
def raw (r β : ℝ) (h : History L n) : ℝ :=
  if finish h.2.1 h.2.2 = h.2.1 ∘ h.1 then
    (n.factorial : ℝ)⁻¹ * weight r β h.2.1 h.2.2 else 0

/-- Joint mass of the permutation, initial configuration and entire finite word. -/
def mass (r β : ℝ) (h : History L n) : ℝ :=
  Real.exp (-(offset L β)) * raw r β h / (Nat.factorial (L ^ 3) * Z L r β)

/-- Signed crossing of the seam L−1 ↔ 0. -/
def across (e : Edge L) (i : Axis) : ℤ :=
  if (e.1 i).val + 1 = L then step e i else 0

def increment (e : Event L) (i : Axis) : ℤ := e.elim 0 fun p => step p.1 i

def crossing (e : Event L) (i : Axis) : ℤ := e.elim 0 fun p => across p.1 i

def winding (w : Word L n) (i : Axis) : ℤ := ∑ j, crossing (w j) i

def displacement (w : Word L n) (i : Axis) : ℤ := ∑ j, increment (w j) i

def hops (w : Word L n) : ℕ := ∑ j, if (w j).isSome then 1 else 0

/-- The sole change to the trace is one unweighted hop b → a at the time cut. -/
def openMass (r β : ℝ) (a b : Site L) (h : History L n) : ℝ :=
  Real.exp (-offset L β) *
    ((n.factorial : ℝ)⁻¹ * weight r β h.2.1 h.2.2 *
      move (L ^ 3) b a (finish h.2.1 h.2.2) (h.2.1 ∘ h.1)) /
    (Nat.factorial (L ^ 3) * Z L r β)

def phase (a : ℝ) (d : ℤ) : ℂ := Complex.exp ((↑(a * d : ℝ) : ℂ) * Complex.I)

/-- The total twist is φ. The phase per forward hop along i is φ / L. -/
def twistedH (L : ℕ) (r : ℝ) (i : Axis) (φ : ℝ) : Matrix (States L) (States L) ℂ :=
  diagonal (fun u => (potential u : ℂ)) -
    (r : ℂ) • ∑ e : Edge L, phase (φ / L) (step e i) •
      (boson (L ^ 3) (src e) (dst e)).map Complex.ofRealHom

def twistedZ (L : ℕ) (r β : ℝ) (i : Axis) (φ : ℝ) : ℂ :=
  trace (exp (-β • twistedH L r i φ))

/-- Second moment of the total integer winding. -/
def W₂ (L : ℕ) (r β : ℝ) (i : Axis) : ℝ :=
  ∑' n, ∑ h : History L n, mass r β h * (winding h.2.2 i : ℝ) ^ 2

def freeEnergy (L : ℕ) (r β : ℝ) (i : Axis) (φ : ℝ) : ℝ :=
  -Real.log (twistedZ L r β i φ).re / β

def stiffness (L : ℕ) (r β : ℝ) (i : Axis) : ℝ :=
  (L : ℝ) ^ 2 * W₂ L r β i / (β * (L : ℝ) ^ 3)

end WordData

open Filter
open scoped Topology

/-! Finite occupation records. In a microstep a site lists one destination per
resident particle. The length of that list may be zero or any number through K. -/

section Routing
abbrev Row (S : Type) (K : ℕ) := Σ n : Fin (K+1), Fin n.val → S
abbrev Draw (S : Type) (K : ℕ) := S → Row S K
abbrev Tape (S : Type) (K n : ℕ) := Fin (n+1) → Draw S K
abbrev Film (S : Type) (K n m : ℕ) := Fin (m+1) → Tape S K n
abbrev Cell (S : Type) (m : ℕ) := Fin (m+1) × S
abbrev Join (S : Type) := (S → ℕ) → (S → ℕ) → ℝ

def atom (h : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) - 1) ^ 2 / ((2 : ℕ) : ℝ) - h * ((n : ℝ) - 1)

def rateRadius (w : ℝ) := Real.exp (-(w/8) - 3) / 1536

variable {S : Type} {K p : ℕ}

def send [DecidableEq S] (z : Row S K) (a : S) : ℕ := ∑ j, if z.2 j = a then 1 else 0

def input (z : Draw S K) : S → ℕ := fun a => (z a).1.val

variable [Fintype S] [DecidableEq S]

def arrive (z : Draw S K) : S → ℕ := fun a => ∑ x, send (z x) a

def idle {S : Type} {K : ℕ} [NeZero K] (a : S) : Row S K :=
  ⟨⟨1, Nat.succ_lt_succ (NeZero.pos K)⟩, fun _ => a⟩

def traffic {E : Type} [Fintype E] (a b : E → S) (k : E → ℝ) : Matrix S S ℝ :=
  ∑ e, single (a e) (b e) (k e)

def cubicRates (L : ℕ) (r : ℝ) := traffic (src (L := L)) dst (fun _ => r)

def tiltedRates (L : ℕ) (r : ℝ) (i : Axis) (a : ℝ) :=
  traffic (src (L := L)) dst fun e => r * Real.exp (a * step e i)
end Routing

section Tapes
variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ}

def glue (v u : S → ℕ) : ℝ := if v = u then 1 else 0

def openJoin (a b : S) (v u : S → ℕ) : ℝ :=
  if ∀ x, u x + (if a = x then 1 else 0) = v x + (if b = x then 1 else 0)
    then v a else 0

def leg (B : Matrix S S ℝ) (t : ℝ) (a b : S) : ℝ :=
  (if a = b then 1 else 0) + t * B a b

def rowWeight (B : Matrix S S ℝ) (h t : ℝ) (a : S) (z : Row S K) : ℝ :=
  Real.exp (-t * atom h z.1.val) * ∏ j, leg B t a (z.2 j)

def drawWeight (B : Matrix S S ℝ) (h t : ℝ) (z : Draw S K) : ℝ :=
  ∏ a, rowWeight B h t a (z a)

def Linked (z : Tape S K n) : Prop :=
  ∀ i : Fin n, arrive (z i.castSucc) = input (z i.succ)

def beginTape (z : Tape S K n) : S → ℕ := input (z 0)

def endTape (z : Tape S K n) : S → ℕ := arrive (z (Fin.last n))

def initial (z : Film S K n m) : S → ℕ := beginTape (z 0)

def finalCount (z : Film S K n m) : S → ℕ := endTape (z (Fin.last m))

def Matched (z : Film S K n m) : Prop :=
  ∀ j : Fin m, endTape (z j.castSucc) = beginTape (z j.succ)

def inward (a : S) (z : Draw S K) : ℕ :=
  ∑ b, if b = a then 0 else send (z b) a

def Clear [NeZero K] (z : Tape S K n) (a : S) : Prop :=
  ∀ i, z i a = idle a ∧ inward a (z i) = 0

def active [NeZero K] (z : Tape S K n) : Finset S := univ.filter fun a => ¬ Clear z a

def support [NeZero K] (z : Film S K n m) : Finset (Cell S m) :=
  univ.filter fun c => c.2 ∈ active (z c.1)

def board (B : Matrix S S ℝ) (h t : ℝ) (g : Join S) (z : Film S K n m) : ℝ :=
  if Matched z ∧ ∀ j, Linked (z j) then
    (∏ j, ∏ i, drawWeight B h t (z j i)) * g (finalCount z) (initial z) else 0

def boardSum (K n m p : ℕ) (B : Matrix S S ℝ) (h w : ℝ) (g : Join S) : ℝ :=
  ∑ z : Film S K n m, if ∑ x, initial z x = p then
    board B h (w / ((n+1:ℕ):ℝ)) g z else 0

def activity (K : ℕ) [NeZero K] (n : ℕ) (B : Matrix S S ℝ) (h w : ℝ)
    (g : Join S) (A : Finset (Cell S m)) : ℝ :=
  ∑ z : Film S K n m, if support z = A then
    board B h (w / ((n+1:ℕ):ℝ)) g z else 0
end Tapes

/-! The intended asymptotic statement. -/
/-- All thermodynamic conclusions at fixed parameters. -/
def AtParameters (s r : ℝ) : Prop :=
  let β := beta s r
  0 < β ∧
  (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℕ, 3 ≤ L →
    0 < Z L r β ∧
    (∀ x y : Site L, |G r β x y| ≤ C * Real.exp (-c * (separation x y : ℝ))) ∧
    (∀ i : Axis, 0 ≤ stiffness L r β i ∧
      stiffness L r β i ≤ C * Real.exp (-c * L) ∧
      stiffness L r β i = (L : ℝ) ^ 2 * deriv (deriv (freeEnergy L r β i)) 0 / (L : ℝ) ^ 3)) ∧
  0 < liminf (fun L : ℕ => P₂ L r β) atTop

/-- The threshold for r may depend on the fixed exchange time s. -/
def Separation3D : Prop :=
  ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ r : ℝ, 0 < r → r ≤ r₀ → AtParameters s r

def allBoard (K n m : ℕ) {S : Type} [Fintype S] [DecidableEq S] (B : Matrix S S ℝ)
    (h w : ℝ) := ∑ z : Film S K n m, board B h (w / ((n+1:ℕ):ℝ)) glue z

/-- First strictly positive visit, allowing return to the starting pin. -/
def hitsExit {α : Type} (f : Perm α) (P : Finset α) (j : α) (B : α → Prop) :=
  ∃ n : ℕ, (f^(n+1)) j ∈ P ∧ B ((f^(n+1)) j) ∧
    ∀ m : ℕ, m < n → (f^(m+1)) j ∉ P

def switchProb {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → Bool → ℝ)
    (A : (ι → Bool) → Prop) : ℝ :=
  ∑ x : ι → Bool, (∏ i, p i (x i)) * (if A x then 1 else 0)

/-- One-body matrix on complex ℓ² with its induced operator norm. -/
def densityOperator (L : ℕ) (r β : ℝ) :
    EuclideanSpace ℂ (Site L) →L[ℂ] EuclideanSpace ℂ (Site L) :=
  (Matrix.toEuclideanLin (Matrix.of fun x y : Site L => (G r β x y : ℂ))).toContinuousLinearMap

/-- Exact finite-size identity for any distribution on labelled permutations. -/
theorem tag_pair (N : ℕ) (hN : 2 ≤ N) (p : Wiring N → ℝ) (hp : ∑ σ, p σ = 1) :
    average p tag = 1 + ((N : ℝ) - 1) * average p pair := by sorry

/-- Finite-size correction for sampling distinct particles. -/
theorem largest_pair (N : ℕ) (hN : 2 ≤ N) (p : Wiring N → ℝ)
    (hpos : ∀ σ, 0 ≤ p σ) (hp : ∑ σ, p σ = 1) :
    (average p largest) ^ 2 ≤ average p pair + 1 / (N : ℝ) := by sorry

/-- No occupation cutoff. Seam permutations and the square-root hopping factors
come from the same normalized labelled basis. -/
theorem particle_basis (N : ℕ) (S : Type) [Fintype S] [DecidableEq S] :
    Function.Surjective (occupation (S := S) (N := N)) ∧
    (∀ u : Occ S N, (labels u).card * seamFactor u = N.factorial) ∧
    (∀ x y : Config S N, Fintype.card (Seam x y) =
      if occupation x = occupation y then seamFactor (occupation x) else 0) ∧
    (inclusion S N)ᵀ * inclusion S N = 1 ∧
    (∀ a b : S, move N a b * inclusion S N = inclusion S N * boson N a b) ∧
    (∀ a : S, boson N a a = diagonal fun u => (number u a : ℝ)) ∧
    (∑ σ : Wiring N, insertedTrace (1 : Matrix (Config S N) (Config S N) ℝ) σ) /
      N.factorial = Fintype.card (Occ S N) := by sorry

/-- The positive canonical partition function, the law of the closing
permutation and the one-body insertion at a common time cut. -/
theorem canonical_ensemble (L : ℕ) (hL : 3 ≤ L) (r β : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ β) :
    Fintype.card (Site L) = L ^ 3 ∧ Fintype.card (Edge L) = 6 * L ^ 3 ∧
    (∀ x y : Site L, separation x y = 1 ↔ ∃! e : Edge L, src e = x ∧ dst e = y) ∧
    (∀ x : Site L, ∃ u : States L, number u x = L ^ 3) ∧
    0 < Z L r β ∧
    (∑ σ, insertedTrace (labelledThermal L r β) σ) / (Nat.factorial (L ^ 3) : ℝ) = Z L r β ∧
    (∀ σ, 0 < prob L r β σ) ∧ (∑ σ, prob L r β σ) = 1 ∧
    (∀ σ : Wiring (L ^ 3),
      pair σ = (∑ C ∈ univ.image (orbit σ), (C.card : ℝ) * (C.card - (1:ℝ))) /
        (((L^3:ℕ):ℝ) * (((L^3:ℕ):ℝ) - 1))) ∧
    P₂ L r β ∈ Set.Icc (0:ℝ) 1 ∧
    (∀ x y : Site L, (∑ σ, insertedTrace (labelledThermal L r β * move (L ^ 3) y x) σ) /
      (Nat.factorial (L ^ 3) * Z L r β) = G r β x y) ∧
    average (prob L r β) tag = 1 + (((L ^ 3 : ℕ) : ℝ) - 1) * P₂ L r β ∧
    (average (prob L r β) largest) ^ 2 ≤ P₂ L r β + 1 / ((L ^ 3 : ℕ) : ℝ) := by sorry

/-- A single positive path expansion, with and without an open one-body insertion. -/
theorem joint_histories (L : ℕ) (r β : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ β) :
    (∀ n (h : History L n), 0 ≤ mass r β h) ∧
    HasSum (fun n => ∑ h : History L n, mass r β h) 1 ∧
    (∀ σ : Wiring (L ^ 3),
      HasSum (fun n => ∑ x : Named L, ∑ w : Word L n, mass r β (σ, x, w)) (prob L r β σ)) ∧
    (∀ a b : Site L,
      HasSum (fun n => ∑ h : History L n, openMass r β a b h) (G r β a b)) ∧
    (∀ a b : Site L, ∀ n (h : History L n), 0 ≤ openMass r β a b h ∧
      (openMass r β a b h ≠ 0 → separation a b ≤ hops h.2.2)) ∧
    (∀ a b : Site L, 0 ≤ G r β a b) ∧
    (∑ a : Site L, G r β a a) = ((L ^ 3 : ℕ) : ℝ) ∧
    (∀ σ : Wiring (L ^ 3), insertedTrace (labelledThermal L 0 β) σ =
      ∑ x : Named L, if x = x ∘ σ then Real.exp (-β * potential (occupation x)) else 0) := by sorry

/-- Integer total winding and the two-sided equilibrium curvature for the same particles. -/
theorem equilibrium_response (L : ℕ) (hL : 3 ≤ L) (r β : ℝ) (hr : 0 ≤ r) (hb : 0 < β)
    (i : Axis) :
    (∀ n (h : History L n), mass r β h ≠ 0 →
      displacement h.2.2 i = L * winding h.2.2 i ∧
      L * (winding h.2.2 i).natAbs ≤ hops h.2.2) ∧
    (∀ φ, (twistedH L r i φ).IsHermitian ∧
      0 < (twistedZ L r β i φ).re ∧
      ((twistedZ L r β i φ).re : ℂ) = twistedZ L r β i φ ∧
      HasSum (fun n => ∑ h : History L n, (mass r β h : ℂ) * phase φ (winding h.2.2 i))
        (twistedZ L r β i φ / (Z L r β : ℂ))) ∧
    Summable (fun n => ∑ h : History L n, mass r β h * (winding h.2.2 i : ℝ) ^ 2) ∧
    HasDerivAt (freeEnergy L r β i) 0 0 ∧
    HasDerivAt (deriv (freeEnergy L r β i)) (W₂ L r β i / β) 0 ∧
    0 ≤ stiffness L r β i ∧
    stiffness L r β i = (L : ℝ) ^ 2 * deriv (deriv (freeEnergy L r β i)) 0 / (L : ℝ) ^ 3 := by sorry

/-- Fixed-volume convergence of the same finite site records to the canonical
partition function, open correlation, and total-displacement generating function. -/
theorem mesh_observables (L : ℕ) (hL : 3 ≤ L) (K : ℕ) (hk : L^3 ≤ K) (m : ℕ)
    (r h w : ℝ) (hr : 0 ≤ r) (hw : 0 < w) :
    let β := ((m+1:ℕ):ℝ) * w
    let D := fun n => boardSum K n m (L^3) (cubicRates L r) h w glue
    Tendsto D atTop (𝓝 (Z L r β)) ∧
    (∀ x y : Site L, Tendsto (fun n =>
      boardSum K n m (L^3) (cubicRates L r) h w (openJoin y x) / D n)
      atTop (𝓝 (G r β x y))) ∧
    (∀ (i : Axis) (a : ℝ), ∃ R : ℝ,
      Tendsto (fun n => boardSum K n m (L^3) (tiltedRates L r i a) h w glue / D n)
        atTop (𝓝 R) ∧
      HasSum (fun n => ∑ z : History L n, mass r β z * Real.exp (a * displacement z.2.2 i)) R) := by sorry

/-- All occupation sectors at a fixed support. The bound is uniform in the
local capacity, the layer count, the time mesh, and the torus size. -/
theorem spacetime_activity (L : ℕ) (hL : 3 ≤ L) (K n m : ℕ) [NeZero K]
    (w h r : ℝ) (hw : 512 ≤ w) (hh : |h| ≤ 3 / 8) (hr : 0 ≤ r) (hr' : r ≤ rateRadius w)
    (A : Finset (Cell (Site L) m)) :
    0 < rateRadius w ∧
    ∀ (i : Axis) (a : ℝ), |a| ≤ 3 →
      let W := activity K n (tiltedRates L r i a) h w
      let C := Real.exp (-(w / 32) * A.card)
      (0 ≤ W glue A ∧ W glue A ≤ C) ∧
      ∀ x y, 0 ≤ W (openJoin x y) A ∧ W (openJoin x y) A ≤ C := by sorry

/-- At fixed temperature one can center the auxiliary finite sum without changing
the unit-filling coefficient. The bounds are uniform in both capacities and meshes. -/
theorem canonical_projection (m : ℕ) (w r : ℝ) (hw : 512 ≤ w) (hr : 0 ≤ r)
    (hr' : r ≤ rateRadius w) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ K n : ℕ, 2 ≤ K →
      let B := cubicRates L r
      let D := boardSum K n m (L^3) B 0 w glue
      1 ≤ D ∧ ∃ h : ℝ, |h| ≤ 1/8 ∧
        boardSum K n m (L^3) B h w glue = D ∧
        (∀ p : ℕ, boardSum K n m p B h w glue ≤ C * D) ∧
        allBoard K n m B h w ≤ C * Real.sqrt ((L^3:ℕ):ℝ) * D := by sorry

/-- Both charge conclusions at the fixed physical temperature, on all tori.
This estimate by itself works at every positive exchange time. -/
theorem charge_decay (s : ℝ) (hs : 0 < s) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      let β := beta s r
      0 < β ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℕ, 3 ≤ L →
        0 < Z L r β ∧
        (∀ x y : Site L, |G r β x y| ≤ C * Real.exp (-c * (separation x y : ℝ))) ∧
        (∀ i : Axis, 0 ≤ stiffness L r β i ∧
          stiffness L r β i ≤ C * Real.exp (-c * L) ∧
          stiffness L r β i = (L : ℝ) ^ 2 * deriv (deriv (freeEnergy L r β i)) 0 / (L : ℝ) ^ 3) := by sorry

/-- Fixed wiring with possible feedback. Every pin may have a different exit set. -/
theorem joint_exits {ι α : Type} [Fintype ι] [DecidableEq ι] [Finite α]
    (p : ι → Bool → ℝ) (hp : ∀ i b, 0 < p i b) (h1 : ∀ i, p i false + p i true = 1)
    (f : (ι → Bool) → Perm α) (a b : ι → α)
    (hs : ∀ i (x y : ι → Bool), (∀ k, k ≠ i → x k = y k) → x i ≠ y i →
      f y (a i) = f x (b i) ∧ f y (b i) = f x (a i) ∧
        ∀ z, z ≠ a i → z ≠ b i → f y z = f x z)
    (P : Finset α) (B : α → α → Prop) :
    switchProb p (fun x => ∀ j ∈ P, hitsExit (f x) P j (B j)) ^ 4 ≤
      ∏ j ∈ P, switchProb p (fun x => hitsExit (f x) P j (B j)) := by sorry

/-- At unit filling on cubic tori, with energy measured in units of the repulsion,
a positive fraction of distinct pairs lie in a common cycle in the limit inferior.
At the very same fixed parameters the one-body function and the equilibrium
stiffness have volume-uniform exponential bounds. -/
theorem separation3D :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        let β := beta s r
        0 < β ∧
        (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℕ, 3 ≤ L →
          0 < Z L r β ∧
          (∀ x y : Site L, |G r β x y| ≤ C * Real.exp (-c * (separation x y : ℝ))) ∧
          (∀ i : Axis, 0 ≤ stiffness L r β i ∧
            stiffness L r β i ≤ C * Real.exp (-c * L) ∧
            stiffness L r β i =
              (L : ℝ) ^ 2 * deriv (deriv (freeEnergy L r β i)) 0 / (L : ℝ) ^ 3)) ∧
        0 < liminf (fun L : ℕ => P₂ L r β) atTop := by sorry

/-- The same range exhibits macroscopic cycles but no extensive eigenvalue of
the one-body density matrix. The operator norm is for complex Euclidean space. -/
theorem one_body_bound :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        let β := beta s r
        AtParameters s r ∧
        (∃ B : ℝ, 0 < B ∧ ∀ L : ℕ, 3 ≤ L → ‖densityOperator L r β‖ ≤ B) ∧
        Tendsto (fun L : ℕ => ‖densityOperator L r β‖ / (L:ℝ)^3) atTop (𝓝 0) := by sorry

end Mott
