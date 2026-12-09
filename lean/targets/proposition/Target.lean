import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace

/-- The disjunction of the two universal converses asked immediately after Corollary 7. -/
def wishpool_target_prop : Prop :=
  let Coordinate {D : ℕ} (d : Fin D → ℕ) := (i : Fin D) → Fin (d i)

  let Tensor {D : ℕ} (d : Fin D → ℕ) := Coordinate d → ℂ

  let Wire {D : ℕ} (d : Fin D → ℕ) (i : Fin D) := Fin (d i) × Fin (d i)

  let fill {D : ℕ} {d : Fin D → ℕ} (a b : Fin D)
      (x : Fin (d a)) (y : Fin (d b)) (z : Coordinate d) : Coordinate d :=
    fun i => if h : i = a then h.symm ▸ x else if h : i = b then h.symm ▸ y else z i

  /- One column pair contributes the reduced density of its two incident strand colors. -/
  let marginalEntry {D : ℕ} {d : Fin D → ℕ} (hd : ∀ i, 0 < d i)
      (ψ : Tensor d) (a b : Fin D) (p : Wire d a) (q : Wire d b) : ℂ :=
    Finset.sum Finset.univ (fun z : Coordinate d =>
      if z a = ⟨0, hd a⟩ ∧ z b = ⟨0, hd b⟩ then
        ψ (fill a b p.1 q.1 z) * star (ψ (fill a b p.2 q.2 z))
      else 0)

  /- Matrix of the tensor product of local linear maps in the product bases. -/
  let productMap {A : Type} [Fintype A] (H : A → Type) {T : A → Type}
      (L : ∀ a, Matrix (T a) (H a) ℂ) :
      Matrix (∀ a, T a) (∀ a, H a) ℂ := fun y x => Finset.prod Finset.univ (fun a => L a (y a) (x a))

  /- Eq. (9) in finite orthonormal bases, allowing two independent local embeddings. -/
  let ReducibleTensor {D : ℕ} {d : Fin D → ℕ} (ψ : Tensor d) : Prop :=
    ∃ (k : ℕ) (S : Fin k → Finset (Fin D)) (dims : Fin k → Fin D → ℕ)
      (η : (j : Fin k) → Tensor (dims j)) (common : Fin D → ℕ)
      (U : (i : Fin D) → Matrix (Fin (common i)) (Fin (d i)) ℂ)
      (V : (i : Fin D) → Matrix (Fin (common i)) ((j : Fin k) → Fin (dims j i)) ℂ),
      (∀ j, S j ≠ Finset.univ) ∧
      (∀ j i, i ∉ S j → dims j i = 1) ∧
      (∀ j, Finset.sum Finset.univ (fun x => Complex.normSq (η j x)) = 1) ∧
      (∀ i, Matrix.conjTranspose (U i) * U i = 1) ∧
      (∀ i, Matrix.conjTranspose (V i) * V i = 1) ∧
      Matrix.mulVec (productMap (fun i => Fin (d i)) U) ψ =
        Matrix.mulVec (productMap (fun i => (j : Fin k) → Fin (dims j i)) V)
          (fun x => Finset.prod Finset.univ (fun j => η j (fun i => x i j)))

  /- Eq. (24) for D = k+3. Each column pair traces all colors other than the
  two strand colors incident to it. Internal strands carry top–bottom pairs. -/
  let contraction (k : ℕ) {d : Fin (k + 3) → ℕ} (hd : ∀ i, 0 < d i)
      (ψ : Tensor d) (σ : Equiv.Perm (Fin (k + 3))) :
      Matrix (Wire d (σ (Fin.last (k + 2)))) (Wire d (σ 0)) ℂ :=
    fun out input =>
      Finset.sum Finset.univ (fun wire : (i : Fin (k + 3)) → Wire d (σ i) =>
        if wire 0 = input ∧ wire (Fin.last (k + 2)) = (if (k + 3) % 2 = 0 then out.swap else out) then
          Finset.prod Finset.univ (fun i : Fin (k + 2) =>
            if i.val % 2 = 0 then
              marginalEntry hd ψ (σ i.castSucc) (σ i.succ) (wire i.castSucc) (wire i.succ)
            else
              marginalEntry hd ψ (σ i.castSucc) (σ i.succ) (wire i.castSucc).swap (wire i.succ).swap)
        else 0)

  let ordered (k : ℕ) {d : Fin (k + 3) → ℕ} (hd : ∀ i, 0 < d i)
      (ψ : Tensor d) (σ : Equiv.Perm (Fin (k + 3))) (n : ℕ) : ℝ :=
    let A := contraction k hd ψ σ
    let X := A * Matrix.conjTranspose A
    (-Real.log ((Matrix.trace (X ^ n)).re / (Matrix.trace X).re ^ n))

  let averaged (k : ℕ) {d : Fin (k + 3) → ℕ} (hd : ∀ i, 0 < d i)
      (ψ : Tensor d) (n : ℕ) : ℝ :=
    Finset.sum Finset.univ (fun σ : Equiv.Perm (Fin (k + 3)) => ordered k hd ψ σ n) /
      (Nat.factorial (k + 3) : ℝ)

  let orderedConverse : Prop :=
    ∀ (k : ℕ) (d : Fin (k + 3) → ℕ) (hd : ∀ i, 0 < d i) (ψ : Tensor d),
      Finset.sum Finset.univ (fun x : Coordinate d => Complex.normSq (ψ x)) = 1 → ¬ ReducibleTensor ψ →
        ∀ n : ℕ, 2 ≤ n → ∀ σ, 0 < ordered k hd ψ σ n

  let averagedConverse : Prop :=
    ∀ (k : ℕ) (d : Fin (k + 3) → ℕ) (hd : ∀ i, 0 < d i) (ψ : Tensor d),
      Finset.sum Finset.univ (fun x : Coordinate d => Complex.normSq (ψ x)) = 1 → ¬ ReducibleTensor ψ →
        ∀ n : ℕ, 2 ≤ n → 0 < averaged k hd ψ n
  orderedConverse ∨ averagedConverse
