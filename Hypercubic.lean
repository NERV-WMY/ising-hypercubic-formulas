import Hypercubic.Long
import Hypercubic.WordPartition
import Hypercubic.FieldChecks
import Hypercubic.FirstTermsSpin
import Hypercubic.Free

/-!
# The hypercubic Ising model

`Hypercubic.long_partition` and `Hypercubic.long_pressure_limit` state the two
expanded formulas. `Hypercubic.uniform_all_dimensions` proves uniform absolute
convergence, and `Hypercubic.field_truncation_refined` bounds the error.

The finite recursion gives the same quantities without angular integration
in `Hypercubic.elementary_partition` and `Hypercubic.elementary_field_limit`.
-/
