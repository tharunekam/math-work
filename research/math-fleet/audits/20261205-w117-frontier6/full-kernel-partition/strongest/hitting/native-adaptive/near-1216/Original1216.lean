import CanonicalCase1216Choice256Original
import CanonicalCase1216Choice246Original
import CanonicalCase1216Choice252Original
import CanonicalCase1216Choice250Original
import Cover1216

namespace Green17Bridge.Cover1216
open Green17Bridge.Historical

theorem original_wider : ExcludesCube counterexampleCNF parentGuard :=
  join GreenHitting.CanonicalCase1216Choice256.signedOriginal
    GreenHitting.CanonicalCase1216Choice246.signedOriginal
    GreenHitting.CanonicalCase1216Choice252.signedOriginal
    GreenHitting.CanonicalCase1216Choice250.signedOriginal

theorem original_canonical : ExcludesCube counterexampleCNF ((historicalTree.guards [])[1216]!) :=
  canonical GreenHitting.CanonicalCase1216Choice256.signedOriginal
    GreenHitting.CanonicalCase1216Choice246.signedOriginal
    GreenHitting.CanonicalCase1216Choice252.signedOriginal
    GreenHitting.CanonicalCase1216Choice250.signedOriginal

end Green17Bridge.Cover1216
#print axioms Green17Bridge.Cover1216.original_wider
#print axioms Green17Bridge.Cover1216.original_canonical
