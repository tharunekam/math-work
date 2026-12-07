module
public import EarlyCoverage
public section
namespace Erdos132.Coverage.FourFiveKeptBounds
open Catalogue Early
set_option maxHeartbeats 0
set_option maxRecDepth 16384
@[expose] def good (i : Id) : Prop :=
  (sites i=4 → kept i=true → 1≤i.val ∧ i.val≤21) ∧
  (sites i=5 → kept i=true → 255≤i.val ∧ i.val≤523)
instance (i : Id) : Decidable (good i) := by unfold good; infer_instance

private theorem b0 : Between (fun j => good (numbered j)) 0 64 :=
  block (fun j => good (numbered j)) 0 64 (by decide +kernel)
private theorem b64 : Between (fun j => good (numbered j)) 64 128 :=
  block (fun j => good (numbered j)) 64 64 (by decide +kernel)
private theorem b128 : Between (fun j => good (numbered j)) 128 192 :=
  block (fun j => good (numbered j)) 128 64 (by decide +kernel)
private theorem b192 : Between (fun j => good (numbered j)) 192 256 :=
  block (fun j => good (numbered j)) 192 64 (by decide +kernel)
private theorem b256 : Between (fun j => good (numbered j)) 256 320 :=
  block (fun j => good (numbered j)) 256 64 (by decide +kernel)
private theorem b320 : Between (fun j => good (numbered j)) 320 384 :=
  block (fun j => good (numbered j)) 320 64 (by decide +kernel)
private theorem b384 : Between (fun j => good (numbered j)) 384 448 :=
  block (fun j => good (numbered j)) 384 64 (by decide +kernel)
private theorem b448 : Between (fun j => good (numbered j)) 448 512 :=
  block (fun j => good (numbered j)) 448 64 (by decide +kernel)
private theorem b512 : Between (fun j => good (numbered j)) 512 576 :=
  block (fun j => good (numbered j)) 512 64 (by decide +kernel)
private theorem b576 : Between (fun j => good (numbered j)) 576 640 :=
  block (fun j => good (numbered j)) 576 64 (by decide +kernel)
private theorem b640 : Between (fun j => good (numbered j)) 640 704 :=
  block (fun j => good (numbered j)) 640 64 (by decide +kernel)
private theorem b704 : Between (fun j => good (numbered j)) 704 768 :=
  block (fun j => good (numbered j)) 704 64 (by decide +kernel)
private theorem b768 : Between (fun j => good (numbered j)) 768 832 :=
  block (fun j => good (numbered j)) 768 64 (by decide +kernel)
private theorem b832 : Between (fun j => good (numbered j)) 832 896 :=
  block (fun j => good (numbered j)) 832 64 (by decide +kernel)
private theorem b896 : Between (fun j => good (numbered j)) 896 960 :=
  block (fun j => good (numbered j)) 896 64 (by decide +kernel)
private theorem b960 : Between (fun j => good (numbered j)) 960 1024 :=
  block (fun j => good (numbered j)) 960 64 (by decide +kernel)
private theorem b1024 : Between (fun j => good (numbered j)) 1024 1088 :=
  block (fun j => good (numbered j)) 1024 64 (by decide +kernel)
private theorem b1088 : Between (fun j => good (numbered j)) 1088 1152 :=
  block (fun j => good (numbered j)) 1088 64 (by decide +kernel)
private theorem b1152 : Between (fun j => good (numbered j)) 1152 1216 :=
  block (fun j => good (numbered j)) 1152 64 (by decide +kernel)
private theorem b1216 : Between (fun j => good (numbered j)) 1216 1280 :=
  block (fun j => good (numbered j)) 1216 64 (by decide +kernel)
private theorem b1280 : Between (fun j => good (numbered j)) 1280 1344 :=
  block (fun j => good (numbered j)) 1280 64 (by decide +kernel)
private theorem b1344 : Between (fun j => good (numbered j)) 1344 1408 :=
  block (fun j => good (numbered j)) 1344 64 (by decide +kernel)
private theorem b1408 : Between (fun j => good (numbered j)) 1408 1472 :=
  block (fun j => good (numbered j)) 1408 64 (by decide +kernel)
private theorem b1472 : Between (fun j => good (numbered j)) 1472 1536 :=
  block (fun j => good (numbered j)) 1472 64 (by decide +kernel)
private theorem b1536 : Between (fun j => good (numbered j)) 1536 1600 :=
  block (fun j => good (numbered j)) 1536 64 (by decide +kernel)
private theorem b1600 : Between (fun j => good (numbered j)) 1600 1664 :=
  block (fun j => good (numbered j)) 1600 64 (by decide +kernel)
private theorem b1664 : Between (fun j => good (numbered j)) 1664 1728 :=
  block (fun j => good (numbered j)) 1664 64 (by decide +kernel)
private theorem b1728 : Between (fun j => good (numbered j)) 1728 1792 :=
  block (fun j => good (numbered j)) 1728 64 (by decide +kernel)
private theorem b1792 : Between (fun j => good (numbered j)) 1792 1856 :=
  block (fun j => good (numbered j)) 1792 64 (by decide +kernel)
private theorem b1856 : Between (fun j => good (numbered j)) 1856 1920 :=
  block (fun j => good (numbered j)) 1856 64 (by decide +kernel)
private theorem b1920 : Between (fun j => good (numbered j)) 1920 1984 :=
  block (fun j => good (numbered j)) 1920 64 (by decide +kernel)
private theorem b1984 : Between (fun j => good (numbered j)) 1984 2048 :=
  block (fun j => good (numbered j)) 1984 64 (by decide +kernel)
private theorem b2048 : Between (fun j => good (numbered j)) 2048 2112 :=
  block (fun j => good (numbered j)) 2048 64 (by decide +kernel)
private theorem b2112 : Between (fun j => good (numbered j)) 2112 2176 :=
  block (fun j => good (numbered j)) 2112 64 (by decide +kernel)
private theorem b2176 : Between (fun j => good (numbered j)) 2176 2240 :=
  block (fun j => good (numbered j)) 2176 64 (by decide +kernel)
private theorem b2240 : Between (fun j => good (numbered j)) 2240 2304 :=
  block (fun j => good (numbered j)) 2240 64 (by decide +kernel)
private theorem b2304 : Between (fun j => good (numbered j)) 2304 2368 :=
  block (fun j => good (numbered j)) 2304 64 (by decide +kernel)
private theorem b2368 : Between (fun j => good (numbered j)) 2368 2432 :=
  block (fun j => good (numbered j)) 2368 64 (by decide +kernel)
private theorem b2432 : Between (fun j => good (numbered j)) 2432 2496 :=
  block (fun j => good (numbered j)) 2432 64 (by decide +kernel)
private theorem b2496 : Between (fun j => good (numbered j)) 2496 2560 :=
  block (fun j => good (numbered j)) 2496 64 (by decide +kernel)
private theorem b2560 : Between (fun j => good (numbered j)) 2560 2624 :=
  block (fun j => good (numbered j)) 2560 64 (by decide +kernel)
private theorem b2624 : Between (fun j => good (numbered j)) 2624 2688 :=
  block (fun j => good (numbered j)) 2624 64 (by decide +kernel)
private theorem b2688 : Between (fun j => good (numbered j)) 2688 2752 :=
  block (fun j => good (numbered j)) 2688 64 (by decide +kernel)
private theorem b2752 : Between (fun j => good (numbered j)) 2752 2816 :=
  block (fun j => good (numbered j)) 2752 64 (by decide +kernel)
private theorem b2816 : Between (fun j => good (numbered j)) 2816 2880 :=
  block (fun j => good (numbered j)) 2816 64 (by decide +kernel)
private theorem b2880 : Between (fun j => good (numbered j)) 2880 2944 :=
  block (fun j => good (numbered j)) 2880 64 (by decide +kernel)
private theorem b2944 : Between (fun j => good (numbered j)) 2944 3008 :=
  block (fun j => good (numbered j)) 2944 64 (by decide +kernel)
private theorem b3008 : Between (fun j => good (numbered j)) 3008 3072 :=
  block (fun j => good (numbered j)) 3008 64 (by decide +kernel)
private theorem b3072 : Between (fun j => good (numbered j)) 3072 3136 :=
  block (fun j => good (numbered j)) 3072 64 (by decide +kernel)
private theorem b3136 : Between (fun j => good (numbered j)) 3136 3200 :=
  block (fun j => good (numbered j)) 3136 64 (by decide +kernel)
private theorem b3200 : Between (fun j => good (numbered j)) 3200 3264 :=
  block (fun j => good (numbered j)) 3200 64 (by decide +kernel)
private theorem b3264 : Between (fun j => good (numbered j)) 3264 3328 :=
  block (fun j => good (numbered j)) 3264 64 (by decide +kernel)
private theorem b3328 : Between (fun j => good (numbered j)) 3328 3392 :=
  block (fun j => good (numbered j)) 3328 64 (by decide +kernel)
private theorem b3392 : Between (fun j => good (numbered j)) 3392 3456 :=
  block (fun j => good (numbered j)) 3392 64 (by decide +kernel)
private theorem b3456 : Between (fun j => good (numbered j)) 3456 3520 :=
  block (fun j => good (numbered j)) 3456 64 (by decide +kernel)
private theorem b3520 : Between (fun j => good (numbered j)) 3520 3584 :=
  block (fun j => good (numbered j)) 3520 64 (by decide +kernel)
private theorem b3584 : Between (fun j => good (numbered j)) 3584 3648 :=
  block (fun j => good (numbered j)) 3584 64 (by decide +kernel)
private theorem b3648 : Between (fun j => good (numbered j)) 3648 3712 :=
  block (fun j => good (numbered j)) 3648 64 (by decide +kernel)
private theorem b3712 : Between (fun j => good (numbered j)) 3712 3776 :=
  block (fun j => good (numbered j)) 3712 64 (by decide +kernel)
private theorem b3776 : Between (fun j => good (numbered j)) 3776 3840 :=
  block (fun j => good (numbered j)) 3776 64 (by decide +kernel)
private theorem b3840 : Between (fun j => good (numbered j)) 3840 3904 :=
  block (fun j => good (numbered j)) 3840 64 (by decide +kernel)
private theorem b3904 : Between (fun j => good (numbered j)) 3904 3968 :=
  block (fun j => good (numbered j)) 3904 64 (by decide +kernel)
private theorem b3968 : Between (fun j => good (numbered j)) 3968 4032 :=
  block (fun j => good (numbered j)) 3968 64 (by decide +kernel)
private theorem b4032 : Between (fun j => good (numbered j)) 4032 4096 :=
  block (fun j => good (numbered j)) 4032 64 (by decide +kernel)
private theorem b4096 : Between (fun j => good (numbered j)) 4096 4160 :=
  block (fun j => good (numbered j)) 4096 64 (by decide +kernel)
private theorem b4160 : Between (fun j => good (numbered j)) 4160 4224 :=
  block (fun j => good (numbered j)) 4160 64 (by decide +kernel)
private theorem b4224 : Between (fun j => good (numbered j)) 4224 4288 :=
  block (fun j => good (numbered j)) 4224 64 (by decide +kernel)
private theorem b4288 : Between (fun j => good (numbered j)) 4288 4352 :=
  block (fun j => good (numbered j)) 4288 64 (by decide +kernel)
private theorem b4352 : Between (fun j => good (numbered j)) 4352 4416 :=
  block (fun j => good (numbered j)) 4352 64 (by decide +kernel)
private theorem b4416 : Between (fun j => good (numbered j)) 4416 4480 :=
  block (fun j => good (numbered j)) 4416 64 (by decide +kernel)
private theorem b4480 : Between (fun j => good (numbered j)) 4480 4544 :=
  block (fun j => good (numbered j)) 4480 64 (by decide +kernel)
private theorem b4544 : Between (fun j => good (numbered j)) 4544 4608 :=
  block (fun j => good (numbered j)) 4544 64 (by decide +kernel)
private theorem b4608 : Between (fun j => good (numbered j)) 4608 4672 :=
  block (fun j => good (numbered j)) 4608 64 (by decide +kernel)
private theorem b4672 : Between (fun j => good (numbered j)) 4672 4736 :=
  block (fun j => good (numbered j)) 4672 64 (by decide +kernel)
private theorem b4736 : Between (fun j => good (numbered j)) 4736 4800 :=
  block (fun j => good (numbered j)) 4736 64 (by decide +kernel)
private theorem b4800 : Between (fun j => good (numbered j)) 4800 4864 :=
  block (fun j => good (numbered j)) 4800 64 (by decide +kernel)
private theorem b4864 : Between (fun j => good (numbered j)) 4864 4928 :=
  block (fun j => good (numbered j)) 4864 64 (by decide +kernel)
private theorem b4928 : Between (fun j => good (numbered j)) 4928 4992 :=
  block (fun j => good (numbered j)) 4928 64 (by decide +kernel)
private theorem b4992 : Between (fun j => good (numbered j)) 4992 5056 :=
  block (fun j => good (numbered j)) 4992 64 (by decide +kernel)
private theorem b5056 : Between (fun j => good (numbered j)) 5056 5120 :=
  block (fun j => good (numbered j)) 5056 64 (by decide +kernel)
private theorem b5120 : Between (fun j => good (numbered j)) 5120 5184 :=
  block (fun j => good (numbered j)) 5120 64 (by decide +kernel)
private theorem b5184 : Between (fun j => good (numbered j)) 5184 5248 :=
  block (fun j => good (numbered j)) 5184 64 (by decide +kernel)
private theorem b5248 : Between (fun j => good (numbered j)) 5248 5312 :=
  block (fun j => good (numbered j)) 5248 64 (by decide +kernel)
private theorem b5312 : Between (fun j => good (numbered j)) 5312 5376 :=
  block (fun j => good (numbered j)) 5312 64 (by decide +kernel)
private theorem b5376 : Between (fun j => good (numbered j)) 5376 5440 :=
  block (fun j => good (numbered j)) 5376 64 (by decide +kernel)
private theorem b5440 : Between (fun j => good (numbered j)) 5440 5504 :=
  block (fun j => good (numbered j)) 5440 64 (by decide +kernel)
private theorem b5504 : Between (fun j => good (numbered j)) 5504 5525 :=
  block (fun j => good (numbered j)) 5504 21 (by decide +kernel)
theorem all (i : Id) : good i := by
  have r : Between (fun j => good (numbered j)) 0 5525 :=
    (split (split (split (split (split (split b0 b64) (split b128 (split b192 b256))) (split (split b320 b384) (split b448 (split b512 b576)))) (split (split (split b640 b704) (split b768 (split b832 b896))) (split (split b960 (split b1024 b1088)) (split b1152 (split b1216 b1280))))) (split (split (split (split b1344 b1408) (split b1472 (split b1536 b1600))) (split (split b1664 (split b1728 b1792)) (split b1856 (split b1920 b1984)))) (split (split (split b2048 b2112) (split b2176 (split b2240 b2304))) (split (split b2368 (split b2432 b2496)) (split b2560 (split b2624 b2688)))))) (split (split (split (split (split b2752 b2816) (split b2880 (split b2944 b3008))) (split (split b3072 (split b3136 b3200)) (split b3264 (split b3328 b3392)))) (split (split (split b3456 b3520) (split b3584 (split b3648 b3712))) (split (split b3776 (split b3840 b3904)) (split b3968 (split b4032 b4096))))) (split (split (split (split b4160 b4224) (split b4288 (split b4352 b4416))) (split (split b4480 (split b4544 b4608)) (split b4672 (split b4736 b4800)))) (split (split (split b4864 b4928) (split b4992 (split b5056 b5120))) (split (split b5184 (split b5248 b5312)) (split b5376 (split b5440 b5504)))))))
  have h := r i.val (Nat.zero_le _) i.isLt
  simpa only [numbered_val] using h
end Erdos132.Coverage.FourFiveKeptBounds
#print axioms Erdos132.Coverage.FourFiveKeptBounds.all
