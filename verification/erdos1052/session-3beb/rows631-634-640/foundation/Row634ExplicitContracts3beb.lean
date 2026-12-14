import lemmas.E1052Session3beb.Row634.Assembly

/- Independent exact-type and axiom review by /root/lean_setup.
Session sess-20261214-0600-3beb. Original contract names and literals retained. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

example : _root_.WitegRejectedCover.ordinaryRows[7]? = some 2833 ∧
    _root_.WitegNumericInstructions.ordinaryCells[7]? = some 0x78000e360ed7eb6d77f7dff50006f41dbbaba3eb475fd1dbda275e803b5aed6776beffaef7fd75df7d77ba3adf5bb7bbdf57d5f7f75074075d075db7fd5d6bfeffffbffff55deeaeb7683bfd7feb7df7feff5ffff7fffdbfffebd5bbadf51b7b7bd777bef7d5a37db6b5b33 :=
  @_root_.E1052H3Ced9.Remaining.Ordinary2833.position

example : _root_.WitegNumericInstructions.test _root_.WitegForest.Mode.ordinary
    2833 0x78000e360ed7eb6d77f7dff50006f41dbbaba3eb475fd1dbda275e803b5aed6776beffaef7fd75df7d77ba3adf5bb7bbdf57d5f7f75074075d075db7fd5d6bfeffffbffff55deeaeb7683bfd7feb7df7feff5ffff7fffdbfffebd5bbadf51b7b7bd777bef7d5a37db6b5b33 = true :=
  @_root_.E1052H3Ced9.Remaining.Ordinary2833.accepted

example : (_root_.WitegForest.searchMode 2833 53
    _root_.WitegForest.Mode.ordinary).unresolved = 0 :=
  @_root_.E1052H3Ced9.Remaining.Ordinary2833.closed

set_option pp.all true
#check @_root_.E1052H3Ced9.Remaining.Ordinary2833.position
#check @_root_.E1052H3Ced9.Remaining.Ordinary2833.accepted
#check @_root_.E1052H3Ced9.Remaining.Ordinary2833.closed
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary2833.position
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary2833.accepted
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary2833.closed
