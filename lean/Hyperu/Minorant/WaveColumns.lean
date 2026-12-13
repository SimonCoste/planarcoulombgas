module

public import Hyperu.Minorant.Columns
public import Hyperu.Minorant.Series

@[expose] public section

/-!
# Damped cosine columns as finite wave superpositions.
-/

open Complex

namespace Hyperu.Minorant

/-- `A_n` as `∑_{j < 16} M_{j;c,n} Φ_{k,t_j}` in the Schwartz class. -/
noncomputable def minorantColumnWave (n : ℝ) (k : ℝ) (hk : 0 < k) : SchwartzMap Plane ℂ :=
  (waveSeries_schwartz hk (columnWaveCoeff n) (columnWaveCoeff_summable n)
      columnWaveFreq columnWaveFreq_le).choose

lemma minorantColumnWave_apply (n : ℝ) (k : ℝ) (hk : 0 < k) (x : Plane) :
    minorantColumnWave n k hk x =
      ∑' j, columnWaveCoeff n j • waveSchwartz k (columnWaveFreq j) hk x :=
  (waveSeries_schwartz hk (columnWaveCoeff n) (columnWaveCoeff_summable n)
    columnWaveFreq columnWaveFreq_le).choose_spec x

noncomputable def columnCotWaveCoeff (n : ℝ) (j : ℕ) : ℂ :=
  if j < 16 then columnCot (j : ℤ) n else 0

lemma columnCotWaveCoeff_summable (n : ℝ) :
    Summable fun j => ‖columnCotWaveCoeff n j‖ :=
  summable_of_ne_finset_zero (s := Finset.range 16) fun j hj => by
    have h16 : ¬ j < 16 := by simpa [Finset.mem_range] using hj
    simp [columnCotWaveCoeff, not_lt.mp h16]

/-- Cotangent column `B_n` as a finite wave superposition. -/
noncomputable def minorantColumnCotWave (n : ℝ) (k : ℝ) (hk : 0 < k) : SchwartzMap Plane ℂ :=
  (waveSeries_schwartz hk (columnCotWaveCoeff n) (columnCotWaveCoeff_summable n)
      columnWaveFreq columnWaveFreq_le).choose

lemma minorantColumnCotWave_apply (n : ℝ) (k : ℝ) (hk : 0 < k) (x : Plane) :
    minorantColumnCotWave n k hk x =
      ∑' j, columnCotWaveCoeff n j • waveSchwartz k (columnWaveFreq j) hk x :=
  (waveSeries_schwartz hk (columnCotWaveCoeff n) (columnCotWaveCoeff_summable n)
    columnWaveFreq columnWaveFreq_le).choose_spec x

end Hyperu.Minorant