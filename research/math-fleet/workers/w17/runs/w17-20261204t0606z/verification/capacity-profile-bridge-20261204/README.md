# Generic fractional capacity-profile bridge

Status: draft sent for hosted Lean kernel checking; not yet a kernel-accepted certificate.

Source blob: 4ff5cb6d707178a31cdb76a17cbc2f452318f00b. The standalone imports Mathlib and defines MathFleetCapacityProfiles.groupMass and orderedEnergy. The main theorem exists_fractional_profile uses a finite class map g:V->K, nonnegative original vertex weights w, and nonnegative allocation a_i no greater than each class's available weight. It explicitly sets t_i=a_i/M_i and s_v=w_v*t_(g v). Zero-mass classes have zero allocation by the capacity hypotheses and yield scale0. A dummy class with zero allocation may hold all vertices outside the selected profile groups.

The theorem proves0<=s_v<=w_v, every class mass exactlya_i, total mass=sum(a_i), and ordered energy bounded by the quotient relation's ordered energy at a. The quotient relation needs only to contain each actual edge's class pair; it need not be an equality or be triangle-free. Edges incident to a zero-allocation dummy class contribute0.

The specialization exists_half_of_group_capacities assumes total allocation1/2 and quotient energy<=1/25 and returns a fractional half-set satisfying the existing MathFleetFractionalRounding.half_to_mask interface after unfolding orderedEnergy/Q. The class map and edge-cover witness, finite numerical profile validity, and any exhaustive residual cover are separate obligations. This draft does not import or claim Lean verification of the62,014-profile bank.

The fiber reindexing proof follows the already checked generic finite-sum argument used for the C5 catalog, with Fin5 replaced by arbitrary finiteK. No custom axioms, sorry or admit occurs.
