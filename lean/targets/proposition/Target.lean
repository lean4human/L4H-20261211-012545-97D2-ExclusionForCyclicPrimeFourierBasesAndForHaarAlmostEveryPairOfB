import Mathlib

open Complex Matrix MeasureTheory
open scoped ComplexOrder

/-- Matrices are written in the standard coordinates of `ℂ^d`; an orthonormal basis is
given by the columns of a unitary matrix.  Left KD symbol for bases `A = (a_x)`,
`B = (b_k)` (columns of `a`, `b`):
`S_C(x,k) = ⟨a_x, C b_k⟩ / ⟨a_x, b_k⟩` (source §1). -/
noncomputable def genSymbol {d : ℕ} (a b C : Matrix (Fin d) (Fin d) ℂ) (x k : Fin d) : ℂ :=
  (aᴴ * C * b) x k / (aᴴ * b) x k

/-- KD-real: every symbol value is real (source §1). -/
def GenKDReal {d : ℕ} (a b C : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ x k, (genSymbol a b C x k).im = 0

/-- SLD equation `(Lρ + ρL)/2 = i[ρ,X]` (source eq. (sld)). -/
def GenIsSLD {d : ℕ} (ρ X L : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (1 / 2 : ℂ) • (L * ρ + ρ * L) = I • (ρ * X - X * ρ)

/-- Mixed-state exclusion for the pair of bases `(a,b)`: for every KD-real density
matrix `ρ`, KD-real Hermitian generator `X` and KD-real Hermitian SLD `L`,
the QFI `Tr(ρ L²)` vanishes (source §1, Corollaries 5–7). -/
def MixedExclusion {d : ℕ} (a b : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ ρ X L : Matrix (Fin d) (Fin d) ℂ,
    ρ.PosSemidef → ρ.trace = 1 → GenKDReal a b ρ →
    X.IsHermitian → GenKDReal a b X →
    L.IsHermitian → GenKDReal a b L → GenIsSLD ρ X L →
    (ρ * L * L).trace = 0

/-- Fourier basis of `ℂ^{ℤ/pℤ}` (labels `0,…,p-1`): `b_k(x) = e^{2πi xk/p}/√p`. -/
noncomputable def fourierMat (p : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  fun x k => Complex.exp (2 * Real.pi * I * ((x : ℕ) * (k : ℕ) : ℂ) / p) / (Real.sqrt p : ℂ)

def wishpool_target_prop : Prop :=
  -- coordinate and Fourier bases of `ℂ^{ℤ/pℤ}`, `p` prime
  (∀ p : ℕ, p.Prime → MixedExclusion (1 : Matrix (Fin p) (Fin p) ℂ) (fourierMat p)) ∧
  -- Haar-almost every pair of bases: the exclusion depends only on the transition matrix,
  -- so take `A` the coordinate basis and `B` the columns of a Haar-random unitary `U`.
  -- Haar measure on the compact group `U(d)` is encoded as an arbitrary finite
  -- left-invariant measure (all such are scalar multiples of Haar measure).
  (∀ (d : ℕ) (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)),
    IsFiniteMeasure μ → μ.IsMulLeftInvariant →
    ∀ᵐ U ∂μ, MixedExclusion (1 : Matrix (Fin d) (Fin d) ℂ)
      ((U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ))
