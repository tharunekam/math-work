import CanonicalCase1443Choice210Original
import CanonicalCase1443Choice192Original
import CanonicalCase1443Choice2011Original
import CanonicalCase1443Choice2012Original
import CanonicalCase1443Choice255Original
import CanonicalCase1443Choice1291Original
import CanonicalCase1443Choice1292Original
import CanonicalCase1443Choice138Original
import CanonicalCase1443Choice156Original
import CanonicalCase1443Choice183Original
import Cover1443

namespace Green17Bridge.Cover1443
open Green17Bridge.Historical

theorem original1443 : ExcludesCube counterexampleCNF ((historicalTree.guards [])[1443]!) :=
  canonical
    GreenHitting.CanonicalCase1443Choice210.signedOriginal
    GreenHitting.CanonicalCase1443Choice192.signedOriginal
    GreenHitting.CanonicalCase1443Choice2011.signedOriginal
    GreenHitting.CanonicalCase1443Choice2012.signedOriginal
    GreenHitting.CanonicalCase1443Choice255.signedOriginal
    GreenHitting.CanonicalCase1443Choice1291.signedOriginal
    GreenHitting.CanonicalCase1443Choice1292.signedOriginal
    GreenHitting.CanonicalCase1443Choice138.signedOriginal
    GreenHitting.CanonicalCase1443Choice156.signedOriginal
    GreenHitting.CanonicalCase1443Choice183.signedOriginal

end Green17Bridge.Cover1443
#print axioms Green17Bridge.Cover1443.original1443
