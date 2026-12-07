import FibreC219Physical
import FibreC311Physical
import FibreC461Physical
import FibreC571Physical
import FibreC679Physical
import FibreC791Physical
import FibreC795Physical
import FibreC797Physical
import FibreC819Physical
import FibreC822Physical
import FibreC870Physical
import FibreC917Physical
import FibreC1133Physical
import FibreC1181Physical
import FibreC1191Physical
import FibreC1205Physical
import FibreC1325Physical
import FibreC1337Physical
import FibreC1351Physical
import FibreC1355Physical
import FibreC1358Physical
import FibreC1385Physical
import FibreC1457Physical
import FibreC1590Physical
import FibreC1635Physical
import FibreC1638Physical
import FibreC1644Physical
import FibreC1733Physical
import FibreC1740Physical
import FibreC1829Physical
import FibreC1834Physical
import FibreC2103Physical
import FibreC2265Physical
import FibreC2277Physical
import FibreC2331Physical
import FibreC2403Physical
import FibreC2439Physical
import FibreC2443Physical
import FibreC2451Physical
import FibreC2457Physical
import FibreC2505Physical
import FibreC2506Physical
import FibreC2587Physical
import FibreC2589Physical
import FibreC2631Physical
import FibreC2638Physical
import FibreC2643Physical
import FibreC2650Physical
import FibreC2674Physical
import FibreC2701Physical
import FibreC2702Physical
import FibreC2710Physical
import FibreC2764Physical
import FibreC2858Physical
import FibreC2865Physical
import FibreC2968Physical
import FibreC3130Physical
import FibreC3155Physical
import FibreC3174Physical
import FibreC3178Physical
import FibreC3211Physical
import FibreC3241Physical
import FibreC3267Physical
import FibreC3270Physical
import FibreC3274Physical
import FibreC3276Physical
import FibreC3349Physical
import FibreC3363Physical
import FibreC3397Physical
import FibreC3468Physical
import FibreC3480Physical
import FibreC3591Physical
import FibreC3621Physical
import FibreC3626Physical
import FibreC3633Physical
import FibreC3668Physical
import FibreC3729Physical
import FibreC3736Physical
import SevenJoint

namespace Erdos142Interval90.SevenProjection
open FourTermInterval

theorem exclude_all_seven {s : Nat → Bool} (free : Free s 90)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45)
    (seven : count s 45 12 = 7) : False :=
  exclude_of_sources
    FibreC219.alternatives
    FibreC311.alternatives
    FibreC461.alternatives
    FibreC571.alternatives
    FibreC679.alternatives
    FibreC791.alternatives
    FibreC795.alternatives
    FibreC797.alternatives
    FibreC819.alternatives
    FibreC822.alternatives
    FibreC870.alternatives
    FibreC917.alternatives
    FibreC1133.alternatives
    FibreC1181.alternatives
    FibreC1191.alternatives
    FibreC1205.alternatives
    FibreC1325.alternatives
    FibreC1337.alternatives
    FibreC1351.alternatives
    FibreC1355.alternatives
    FibreC1358.alternatives
    FibreC1385.alternatives
    FibreC1457.alternatives
    FibreC1590.alternatives
    FibreC1635.alternatives
    FibreC1638.alternatives
    FibreC1644.alternatives
    FibreC1733.alternatives
    FibreC1740.alternatives
    FibreC1829.alternatives
    FibreC1834.alternatives
    FibreC2103.alternatives
    FibreC2265.alternatives
    FibreC2277.alternatives
    FibreC2331.alternatives
    FibreC2403.alternatives
    FibreC2439.alternatives
    FibreC2443.alternatives
    FibreC2451.alternatives
    FibreC2457.alternatives
    FibreC2505.alternatives
    FibreC2506.alternatives
    FibreC2587.alternatives
    FibreC2589.alternatives
    FibreC2631.alternatives
    FibreC2638.alternatives
    FibreC2643.alternatives
    FibreC2650.alternatives
    FibreC2674.alternatives
    FibreC2701.alternatives
    FibreC2702.alternatives
    FibreC2710.alternatives
    FibreC2764.alternatives
    FibreC2858.alternatives
    FibreC2865.alternatives
    FibreC2968.alternatives
    FibreC3130.alternatives
    FibreC3155.alternatives
    FibreC3174.alternatives
    FibreC3178.alternatives
    FibreC3211.alternatives
    FibreC3241.alternatives
    FibreC3267.alternatives
    FibreC3270.alternatives
    FibreC3274.alternatives
    FibreC3276.alternatives
    FibreC3349.alternatives
    FibreC3363.alternatives
    FibreC3397.alternatives
    FibreC3468.alternatives
    FibreC3480.alternatives
    FibreC3591.alternatives
    FibreC3621.alternatives
    FibreC3626.alternatives
    FibreC3633.alternatives
    FibreC3668.alternatives
    FibreC3729.alternatives
    FibreC3736.alternatives
    free left right seven

#print axioms exclude_all_seven
end Erdos142Interval90.SevenProjection
