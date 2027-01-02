module

import HigherToposTheory

-- Public geometric facts used by the CW skeleton homotopy descent.
example : List Lean.Name :=
  [``HigherToposTheory.classicalCWNextSkeleton_cover,
   ``HigherToposTheory.classicalCWDisksToSkeleton_mem_previous_iff,
   ``HigherToposTheory.classicalCWDisksToSkeleton_eq_of_outside,
   ``HigherToposTheory.classicalCWNextSkeleton_isClosed_of_restrictions]
