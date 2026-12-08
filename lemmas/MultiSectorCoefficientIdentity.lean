import Init

/-! Finite Möbius inversion of the odd-index cyclotomic divisor products. -/
namespace MultiSectorCoefficientIdentity

/-- All positive divisors in increasing order. -/
def divisorScan (n : Nat) : List Nat := (List.range' 1 n).filter (fun d => n % d == 0)

/-- A cache of divisor lists at the 500 odd indices used by the certificate. -/
private def cache : Array (List Nat) := #[
  [1], [1, 3], [1, 5], [1, 7], [1, 3, 9], [1, 11],
  [1, 13], [1, 3, 5, 15], [1, 17], [1, 19], [1, 3, 7, 21], [1, 23],
  [1, 5, 25], [1, 3, 9, 27], [1, 29], [1, 31], [1, 3, 11, 33], [1, 5, 7, 35],
  [1, 37], [1, 3, 13, 39], [1, 41], [1, 43], [1, 3, 5, 9, 15, 45], [1, 47],
  [1, 7, 49], [1, 3, 17, 51], [1, 53], [1, 5, 11, 55], [1, 3, 19, 57], [1, 59],
  [1, 61], [1, 3, 7, 9, 21, 63], [1, 5, 13, 65], [1, 67], [1, 3, 23, 69], [1, 71],
  [1, 73], [1, 3, 5, 15, 25, 75], [1, 7, 11, 77], [1, 79], [1, 3, 9, 27, 81], [1, 83],
  [1, 5, 17, 85], [1, 3, 29, 87], [1, 89], [1, 7, 13, 91], [1, 3, 31, 93], [1, 5, 19, 95],
  [1, 97], [1, 3, 9, 11, 33, 99], [1, 101], [1, 103], [1, 3, 5, 7, 15, 21, 35, 105], [1, 107],
  [1, 109], [1, 3, 37, 111], [1, 113], [1, 5, 23, 115], [1, 3, 9, 13, 39, 117], [1, 7, 17, 119],
  [1, 11, 121], [1, 3, 41, 123], [1, 5, 25, 125], [1, 127], [1, 3, 43, 129], [1, 131],
  [1, 7, 19, 133], [1, 3, 5, 9, 15, 27, 45, 135], [1, 137], [1, 139], [1, 3, 47, 141], [1, 11, 13, 143],
  [1, 5, 29, 145], [1, 3, 7, 21, 49, 147], [1, 149], [1, 151], [1, 3, 9, 17, 51, 153], [1, 5, 31, 155],
  [1, 157], [1, 3, 53, 159], [1, 7, 23, 161], [1, 163], [1, 3, 5, 11, 15, 33, 55, 165], [1, 167],
  [1, 13, 169], [1, 3, 9, 19, 57, 171], [1, 173], [1, 5, 7, 25, 35, 175], [1, 3, 59, 177], [1, 179],
  [1, 181], [1, 3, 61, 183], [1, 5, 37, 185], [1, 11, 17, 187], [1, 3, 7, 9, 21, 27, 63, 189], [1, 191],
  [1, 193], [1, 3, 5, 13, 15, 39, 65, 195], [1, 197], [1, 199], [1, 3, 67, 201], [1, 7, 29, 203],
  [1, 5, 41, 205], [1, 3, 9, 23, 69, 207], [1, 11, 19, 209], [1, 211], [1, 3, 71, 213], [1, 5, 43, 215],
  [1, 7, 31, 217], [1, 3, 73, 219], [1, 13, 17, 221], [1, 223], [1, 3, 5, 9, 15, 25, 45, 75, 225], [1, 227],
  [1, 229], [1, 3, 7, 11, 21, 33, 77, 231], [1, 233], [1, 5, 47, 235], [1, 3, 79, 237], [1, 239],
  [1, 241], [1, 3, 9, 27, 81, 243], [1, 5, 7, 35, 49, 245], [1, 13, 19, 247], [1, 3, 83, 249], [1, 251],
  [1, 11, 23, 253], [1, 3, 5, 15, 17, 51, 85, 255], [1, 257], [1, 7, 37, 259], [1, 3, 9, 29, 87, 261], [1, 263],
  [1, 5, 53, 265], [1, 3, 89, 267], [1, 269], [1, 271], [1, 3, 7, 13, 21, 39, 91, 273], [1, 5, 11, 25, 55, 275],
  [1, 277], [1, 3, 9, 31, 93, 279], [1, 281], [1, 283], [1, 3, 5, 15, 19, 57, 95, 285], [1, 7, 41, 287],
  [1, 17, 289], [1, 3, 97, 291], [1, 293], [1, 5, 59, 295], [1, 3, 9, 11, 27, 33, 99, 297], [1, 13, 23, 299],
  [1, 7, 43, 301], [1, 3, 101, 303], [1, 5, 61, 305], [1, 307], [1, 3, 103, 309], [1, 311],
  [1, 313], [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315], [1, 317], [1, 11, 29, 319], [1, 3, 107, 321], [1, 17, 19, 323],
  [1, 5, 13, 25, 65, 325], [1, 3, 109, 327], [1, 7, 47, 329], [1, 331], [1, 3, 9, 37, 111, 333], [1, 5, 67, 335],
  [1, 337], [1, 3, 113, 339], [1, 11, 31, 341], [1, 7, 49, 343], [1, 3, 5, 15, 23, 69, 115, 345], [1, 347],
  [1, 349], [1, 3, 9, 13, 27, 39, 117, 351], [1, 353], [1, 5, 71, 355], [1, 3, 7, 17, 21, 51, 119, 357], [1, 359],
  [1, 19, 361], [1, 3, 11, 33, 121, 363], [1, 5, 73, 365], [1, 367], [1, 3, 9, 41, 123, 369], [1, 7, 53, 371],
  [1, 373], [1, 3, 5, 15, 25, 75, 125, 375], [1, 13, 29, 377], [1, 379], [1, 3, 127, 381], [1, 383],
  [1, 5, 7, 11, 35, 55, 77, 385], [1, 3, 9, 43, 129, 387], [1, 389], [1, 17, 23, 391], [1, 3, 131, 393], [1, 5, 79, 395],
  [1, 397], [1, 3, 7, 19, 21, 57, 133, 399], [1, 401], [1, 13, 31, 403], [1, 3, 5, 9, 15, 27, 45, 81, 135, 405], [1, 11, 37, 407],
  [1, 409], [1, 3, 137, 411], [1, 7, 59, 413], [1, 5, 83, 415], [1, 3, 139, 417], [1, 419],
  [1, 421], [1, 3, 9, 47, 141, 423], [1, 5, 17, 25, 85, 425], [1, 7, 61, 427], [1, 3, 11, 13, 33, 39, 143, 429], [1, 431],
  [1, 433], [1, 3, 5, 15, 29, 87, 145, 435], [1, 19, 23, 437], [1, 439], [1, 3, 7, 9, 21, 49, 63, 147, 441], [1, 443],
  [1, 5, 89, 445], [1, 3, 149, 447], [1, 449], [1, 11, 41, 451], [1, 3, 151, 453], [1, 5, 7, 13, 35, 65, 91, 455],
  [1, 457], [1, 3, 9, 17, 27, 51, 153, 459], [1, 461], [1, 463], [1, 3, 5, 15, 31, 93, 155, 465], [1, 467],
  [1, 7, 67, 469], [1, 3, 157, 471], [1, 11, 43, 473], [1, 5, 19, 25, 95, 475], [1, 3, 9, 53, 159, 477], [1, 479],
  [1, 13, 37, 481], [1, 3, 7, 21, 23, 69, 161, 483], [1, 5, 97, 485], [1, 487], [1, 3, 163, 489], [1, 491],
  [1, 17, 29, 493], [1, 3, 5, 9, 11, 15, 33, 45, 55, 99, 165, 495], [1, 7, 71, 497], [1, 499], [1, 3, 167, 501], [1, 503],
  [1, 5, 101, 505], [1, 3, 13, 39, 169, 507], [1, 509], [1, 7, 73, 511], [1, 3, 9, 19, 27, 57, 171, 513], [1, 5, 103, 515],
  [1, 11, 47, 517], [1, 3, 173, 519], [1, 521], [1, 523], [1, 3, 5, 7, 15, 21, 25, 35, 75, 105, 175, 525], [1, 17, 31, 527],
  [1, 23, 529], [1, 3, 9, 59, 177, 531], [1, 13, 41, 533], [1, 5, 107, 535], [1, 3, 179, 537], [1, 7, 11, 49, 77, 539],
  [1, 541], [1, 3, 181, 543], [1, 5, 109, 545], [1, 547], [1, 3, 9, 61, 183, 549], [1, 19, 29, 551],
  [1, 7, 79, 553], [1, 3, 5, 15, 37, 111, 185, 555], [1, 557], [1, 13, 43, 559], [1, 3, 11, 17, 33, 51, 187, 561], [1, 563],
  [1, 5, 113, 565], [1, 3, 7, 9, 21, 27, 63, 81, 189, 567], [1, 569], [1, 571], [1, 3, 191, 573], [1, 5, 23, 25, 115, 575],
  [1, 577], [1, 3, 193, 579], [1, 7, 83, 581], [1, 11, 53, 583], [1, 3, 5, 9, 13, 15, 39, 45, 65, 117, 195, 585], [1, 587],
  [1, 19, 31, 589], [1, 3, 197, 591], [1, 593], [1, 5, 7, 17, 35, 85, 119, 595], [1, 3, 199, 597], [1, 599],
  [1, 601], [1, 3, 9, 67, 201, 603], [1, 5, 11, 55, 121, 605], [1, 607], [1, 3, 7, 21, 29, 87, 203, 609], [1, 13, 47, 611],
  [1, 613], [1, 3, 5, 15, 41, 123, 205, 615], [1, 617], [1, 619], [1, 3, 9, 23, 27, 69, 207, 621], [1, 7, 89, 623],
  [1, 5, 25, 125, 625], [1, 3, 11, 19, 33, 57, 209, 627], [1, 17, 37, 629], [1, 631], [1, 3, 211, 633], [1, 5, 127, 635],
  [1, 7, 13, 49, 91, 637], [1, 3, 9, 71, 213, 639], [1, 641], [1, 643], [1, 3, 5, 15, 43, 129, 215, 645], [1, 647],
  [1, 11, 59, 649], [1, 3, 7, 21, 31, 93, 217, 651], [1, 653], [1, 5, 131, 655], [1, 3, 9, 73, 219, 657], [1, 659],
  [1, 661], [1, 3, 13, 17, 39, 51, 221, 663], [1, 5, 7, 19, 35, 95, 133, 665], [1, 23, 29, 667], [1, 3, 223, 669], [1, 11, 61, 671],
  [1, 673], [1, 3, 5, 9, 15, 25, 27, 45, 75, 135, 225, 675], [1, 677], [1, 7, 97, 679], [1, 3, 227, 681], [1, 683],
  [1, 5, 137, 685], [1, 3, 229, 687], [1, 13, 53, 689], [1, 691], [1, 3, 7, 9, 11, 21, 33, 63, 77, 99, 231, 693], [1, 5, 139, 695],
  [1, 17, 41, 697], [1, 3, 233, 699], [1, 701], [1, 19, 37, 703], [1, 3, 5, 15, 47, 141, 235, 705], [1, 7, 101, 707],
  [1, 709], [1, 3, 9, 79, 237, 711], [1, 23, 31, 713], [1, 5, 11, 13, 55, 65, 143, 715], [1, 3, 239, 717], [1, 719],
  [1, 7, 103, 721], [1, 3, 241, 723], [1, 5, 25, 29, 145, 725], [1, 727], [1, 3, 9, 27, 81, 243, 729], [1, 17, 43, 731],
  [1, 733], [1, 3, 5, 7, 15, 21, 35, 49, 105, 147, 245, 735], [1, 11, 67, 737], [1, 739], [1, 3, 13, 19, 39, 57, 247, 741], [1, 743],
  [1, 5, 149, 745], [1, 3, 9, 83, 249, 747], [1, 7, 107, 749], [1, 751], [1, 3, 251, 753], [1, 5, 151, 755],
  [1, 757], [1, 3, 11, 23, 33, 69, 253, 759], [1, 761], [1, 7, 109, 763], [1, 3, 5, 9, 15, 17, 45, 51, 85, 153, 255, 765], [1, 13, 59, 767],
  [1, 769], [1, 3, 257, 771], [1, 773], [1, 5, 25, 31, 155, 775], [1, 3, 7, 21, 37, 111, 259, 777], [1, 19, 41, 779],
  [1, 11, 71, 781], [1, 3, 9, 27, 29, 87, 261, 783], [1, 5, 157, 785], [1, 787], [1, 3, 263, 789], [1, 7, 113, 791],
  [1, 13, 61, 793], [1, 3, 5, 15, 53, 159, 265, 795], [1, 797], [1, 17, 47, 799], [1, 3, 9, 89, 267, 801], [1, 11, 73, 803],
  [1, 5, 7, 23, 35, 115, 161, 805], [1, 3, 269, 807], [1, 809], [1, 811], [1, 3, 271, 813], [1, 5, 163, 815],
  [1, 19, 43, 817], [1, 3, 7, 9, 13, 21, 39, 63, 91, 117, 273, 819], [1, 821], [1, 823], [1, 3, 5, 11, 15, 25, 33, 55, 75, 165, 275, 825], [1, 827],
  [1, 829], [1, 3, 277, 831], [1, 7, 17, 49, 119, 833], [1, 5, 167, 835], [1, 3, 9, 27, 31, 93, 279, 837], [1, 839],
  [1, 29, 841], [1, 3, 281, 843], [1, 5, 13, 65, 169, 845], [1, 7, 11, 77, 121, 847], [1, 3, 283, 849], [1, 23, 37, 851],
  [1, 853], [1, 3, 5, 9, 15, 19, 45, 57, 95, 171, 285, 855], [1, 857], [1, 859], [1, 3, 7, 21, 41, 123, 287, 861], [1, 863],
  [1, 5, 173, 865], [1, 3, 17, 51, 289, 867], [1, 11, 79, 869], [1, 13, 67, 871], [1, 3, 9, 97, 291, 873], [1, 5, 7, 25, 35, 125, 175, 875],
  [1, 877], [1, 3, 293, 879], [1, 881], [1, 883], [1, 3, 5, 15, 59, 177, 295, 885], [1, 887],
  [1, 7, 127, 889], [1, 3, 9, 11, 27, 33, 81, 99, 297, 891], [1, 19, 47, 893], [1, 5, 179, 895], [1, 3, 13, 23, 39, 69, 299, 897], [1, 29, 31, 899],
  [1, 17, 53, 901], [1, 3, 7, 21, 43, 129, 301, 903], [1, 5, 181, 905], [1, 907], [1, 3, 9, 101, 303, 909], [1, 911],
  [1, 11, 83, 913], [1, 3, 5, 15, 61, 183, 305, 915], [1, 7, 131, 917], [1, 919], [1, 3, 307, 921], [1, 13, 71, 923],
  [1, 5, 25, 37, 185, 925], [1, 3, 9, 103, 309, 927], [1, 929], [1, 7, 19, 49, 133, 931], [1, 3, 311, 933], [1, 5, 11, 17, 55, 85, 187, 935],
  [1, 937], [1, 3, 313, 939], [1, 941], [1, 23, 41, 943], [1, 3, 5, 7, 9, 15, 21, 27, 35, 45, 63, 105, 135, 189, 315, 945], [1, 947],
  [1, 13, 73, 949], [1, 3, 317, 951], [1, 953], [1, 5, 191, 955], [1, 3, 11, 29, 33, 87, 319, 957], [1, 7, 137, 959],
  [1, 31, 961], [1, 3, 9, 107, 321, 963], [1, 5, 193, 965], [1, 967], [1, 3, 17, 19, 51, 57, 323, 969], [1, 971],
  [1, 7, 139, 973], [1, 3, 5, 13, 15, 25, 39, 65, 75, 195, 325, 975], [1, 977], [1, 11, 89, 979], [1, 3, 9, 109, 327, 981], [1, 983],
  [1, 5, 197, 985], [1, 3, 7, 21, 47, 141, 329, 987], [1, 23, 43, 989], [1, 991], [1, 3, 331, 993], [1, 5, 199, 995],
  [1, 997], [1, 3, 9, 27, 37, 111, 333, 999]
]

private def cached (n : Nat) : List Nat := (cache[n/2]?).getD []

def divisors (n : Nat) : List Nat :=
  if n % 2 = 1 ∧ n ≤ 999 then cached n else divisorScan n

private theorem index_form {n : Nat} (odd : n%2=1) (limit : n≤999) :
    ∃ i : Fin 500, n = 2*i.val+1 := ⟨⟨n/2,by omega⟩,by dsimp; omega⟩

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_0 : ∀ i : Fin 10, cached (2*(0+i.val)+1) = divisorScan (2*(0+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_1 : ∀ i : Fin 10, cached (2*(10+i.val)+1) = divisorScan (2*(10+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_2 : ∀ i : Fin 10, cached (2*(20+i.val)+1) = divisorScan (2*(20+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_3 : ∀ i : Fin 10, cached (2*(30+i.val)+1) = divisorScan (2*(30+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_4 : ∀ i : Fin 10, cached (2*(40+i.val)+1) = divisorScan (2*(40+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_5 : ∀ i : Fin 10, cached (2*(50+i.val)+1) = divisorScan (2*(50+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_6 : ∀ i : Fin 10, cached (2*(60+i.val)+1) = divisorScan (2*(60+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_7 : ∀ i : Fin 10, cached (2*(70+i.val)+1) = divisorScan (2*(70+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_8 : ∀ i : Fin 10, cached (2*(80+i.val)+1) = divisorScan (2*(80+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_9 : ∀ i : Fin 10, cached (2*(90+i.val)+1) = divisorScan (2*(90+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_10 : ∀ i : Fin 10, cached (2*(100+i.val)+1) = divisorScan (2*(100+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_11 : ∀ i : Fin 10, cached (2*(110+i.val)+1) = divisorScan (2*(110+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_12 : ∀ i : Fin 10, cached (2*(120+i.val)+1) = divisorScan (2*(120+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_13 : ∀ i : Fin 10, cached (2*(130+i.val)+1) = divisorScan (2*(130+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_14 : ∀ i : Fin 10, cached (2*(140+i.val)+1) = divisorScan (2*(140+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_15 : ∀ i : Fin 10, cached (2*(150+i.val)+1) = divisorScan (2*(150+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_16 : ∀ i : Fin 10, cached (2*(160+i.val)+1) = divisorScan (2*(160+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_17 : ∀ i : Fin 10, cached (2*(170+i.val)+1) = divisorScan (2*(170+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_18 : ∀ i : Fin 10, cached (2*(180+i.val)+1) = divisorScan (2*(180+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_19 : ∀ i : Fin 10, cached (2*(190+i.val)+1) = divisorScan (2*(190+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_20 : ∀ i : Fin 10, cached (2*(200+i.val)+1) = divisorScan (2*(200+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_21 : ∀ i : Fin 10, cached (2*(210+i.val)+1) = divisorScan (2*(210+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_22 : ∀ i : Fin 10, cached (2*(220+i.val)+1) = divisorScan (2*(220+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_23 : ∀ i : Fin 10, cached (2*(230+i.val)+1) = divisorScan (2*(230+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_24 : ∀ i : Fin 10, cached (2*(240+i.val)+1) = divisorScan (2*(240+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_25 : ∀ i : Fin 10, cached (2*(250+i.val)+1) = divisorScan (2*(250+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_26 : ∀ i : Fin 10, cached (2*(260+i.val)+1) = divisorScan (2*(260+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_27 : ∀ i : Fin 10, cached (2*(270+i.val)+1) = divisorScan (2*(270+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_28 : ∀ i : Fin 10, cached (2*(280+i.val)+1) = divisorScan (2*(280+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_29 : ∀ i : Fin 10, cached (2*(290+i.val)+1) = divisorScan (2*(290+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_30 : ∀ i : Fin 10, cached (2*(300+i.val)+1) = divisorScan (2*(300+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_31 : ∀ i : Fin 10, cached (2*(310+i.val)+1) = divisorScan (2*(310+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_32 : ∀ i : Fin 10, cached (2*(320+i.val)+1) = divisorScan (2*(320+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_33 : ∀ i : Fin 10, cached (2*(330+i.val)+1) = divisorScan (2*(330+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_34 : ∀ i : Fin 10, cached (2*(340+i.val)+1) = divisorScan (2*(340+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_35 : ∀ i : Fin 10, cached (2*(350+i.val)+1) = divisorScan (2*(350+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_36 : ∀ i : Fin 10, cached (2*(360+i.val)+1) = divisorScan (2*(360+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_37 : ∀ i : Fin 10, cached (2*(370+i.val)+1) = divisorScan (2*(370+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_38 : ∀ i : Fin 10, cached (2*(380+i.val)+1) = divisorScan (2*(380+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_39 : ∀ i : Fin 10, cached (2*(390+i.val)+1) = divisorScan (2*(390+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_40 : ∀ i : Fin 10, cached (2*(400+i.val)+1) = divisorScan (2*(400+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_41 : ∀ i : Fin 10, cached (2*(410+i.val)+1) = divisorScan (2*(410+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_42 : ∀ i : Fin 10, cached (2*(420+i.val)+1) = divisorScan (2*(420+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_43 : ∀ i : Fin 10, cached (2*(430+i.val)+1) = divisorScan (2*(430+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_44 : ∀ i : Fin 10, cached (2*(440+i.val)+1) = divisorScan (2*(440+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_45 : ∀ i : Fin 10, cached (2*(450+i.val)+1) = divisorScan (2*(450+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_46 : ∀ i : Fin 10, cached (2*(460+i.val)+1) = divisorScan (2*(460+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_47 : ∀ i : Fin 10, cached (2*(470+i.val)+1) = divisorScan (2*(470+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_48 : ∀ i : Fin 10, cached (2*(480+i.val)+1) = divisorScan (2*(480+i.val)+1) := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem cache_eq_49 : ∀ i : Fin 10, cached (2*(490+i.val)+1) = divisorScan (2*(490+i.val)+1) := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cache_eq (i : Fin 500) : cached (2*(i.val)+1) = divisorScan (2*(i.val)+1) := by
  by_cases h0_50 : i.val < 250
  ·
    by_cases h0_25 : i.val < 120
    ·
      by_cases h0_12 : i.val < 60
      ·
        by_cases h0_6 : i.val < 30
        ·
          by_cases h0_3 : i.val < 10
          ·
            have hindex : 0 + (i.val - 0) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using cache_eq_0 ⟨i.val - 0, by omega⟩
          ·
            by_cases h1_3 : i.val < 20
            ·
              have hindex : 10 + (i.val - 10) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_1 ⟨i.val - 10, by omega⟩
            ·
              have hindex : 20 + (i.val - 20) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_2 ⟨i.val - 20, by omega⟩
        ·
          by_cases h3_6 : i.val < 40
          ·
            have hindex : 30 + (i.val - 30) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using cache_eq_3 ⟨i.val - 30, by omega⟩
          ·
            by_cases h4_6 : i.val < 50
            ·
              have hindex : 40 + (i.val - 40) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_4 ⟨i.val - 40, by omega⟩
            ·
              have hindex : 50 + (i.val - 50) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_5 ⟨i.val - 50, by omega⟩
      ·
        by_cases h6_12 : i.val < 90
        ·
          by_cases h6_9 : i.val < 70
          ·
            have hindex : 60 + (i.val - 60) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using cache_eq_6 ⟨i.val - 60, by omega⟩
          ·
            by_cases h7_9 : i.val < 80
            ·
              have hindex : 70 + (i.val - 70) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_7 ⟨i.val - 70, by omega⟩
            ·
              have hindex : 80 + (i.val - 80) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_8 ⟨i.val - 80, by omega⟩
        ·
          by_cases h9_12 : i.val < 100
          ·
            have hindex : 90 + (i.val - 90) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using cache_eq_9 ⟨i.val - 90, by omega⟩
          ·
            by_cases h10_12 : i.val < 110
            ·
              have hindex : 100 + (i.val - 100) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_10 ⟨i.val - 100, by omega⟩
            ·
              have hindex : 110 + (i.val - 110) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_11 ⟨i.val - 110, by omega⟩
    ·
      by_cases h12_25 : i.val < 180
      ·
        by_cases h12_18 : i.val < 150
        ·
          by_cases h12_15 : i.val < 130
          ·
            have hindex : 120 + (i.val - 120) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using cache_eq_12 ⟨i.val - 120, by omega⟩
          ·
            by_cases h13_15 : i.val < 140
            ·
              have hindex : 130 + (i.val - 130) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_13 ⟨i.val - 130, by omega⟩
            ·
              have hindex : 140 + (i.val - 140) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_14 ⟨i.val - 140, by omega⟩
        ·
          by_cases h15_18 : i.val < 160
          ·
            have hindex : 150 + (i.val - 150) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using cache_eq_15 ⟨i.val - 150, by omega⟩
          ·
            by_cases h16_18 : i.val < 170
            ·
              have hindex : 160 + (i.val - 160) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_16 ⟨i.val - 160, by omega⟩
            ·
              have hindex : 170 + (i.val - 170) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_17 ⟨i.val - 170, by omega⟩
      ·
        by_cases h18_25 : i.val < 210
        ·
          by_cases h18_21 : i.val < 190
          ·
            have hindex : 180 + (i.val - 180) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using cache_eq_18 ⟨i.val - 180, by omega⟩
          ·
            by_cases h19_21 : i.val < 200
            ·
              have hindex : 190 + (i.val - 190) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_19 ⟨i.val - 190, by omega⟩
            ·
              have hindex : 200 + (i.val - 200) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_20 ⟨i.val - 200, by omega⟩
        ·
          by_cases h21_25 : i.val < 230
          ·
            by_cases h21_23 : i.val < 220
            ·
              have hindex : 210 + (i.val - 210) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_21 ⟨i.val - 210, by omega⟩
            ·
              have hindex : 220 + (i.val - 220) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_22 ⟨i.val - 220, by omega⟩
          ·
            by_cases h23_25 : i.val < 240
            ·
              have hindex : 230 + (i.val - 230) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_23 ⟨i.val - 230, by omega⟩
            ·
              have hindex : 240 + (i.val - 240) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_24 ⟨i.val - 240, by omega⟩
  ·
    by_cases h25_50 : i.val < 370
    ·
      by_cases h25_37 : i.val < 310
      ·
        by_cases h25_31 : i.val < 280
        ·
          by_cases h25_28 : i.val < 260
          ·
            have hindex : 250 + (i.val - 250) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using cache_eq_25 ⟨i.val - 250, by omega⟩
          ·
            by_cases h26_28 : i.val < 270
            ·
              have hindex : 260 + (i.val - 260) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_26 ⟨i.val - 260, by omega⟩
            ·
              have hindex : 270 + (i.val - 270) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_27 ⟨i.val - 270, by omega⟩
        ·
          by_cases h28_31 : i.val < 290
          ·
            have hindex : 280 + (i.val - 280) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using cache_eq_28 ⟨i.val - 280, by omega⟩
          ·
            by_cases h29_31 : i.val < 300
            ·
              have hindex : 290 + (i.val - 290) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_29 ⟨i.val - 290, by omega⟩
            ·
              have hindex : 300 + (i.val - 300) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_30 ⟨i.val - 300, by omega⟩
      ·
        by_cases h31_37 : i.val < 340
        ·
          by_cases h31_34 : i.val < 320
          ·
            have hindex : 310 + (i.val - 310) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using cache_eq_31 ⟨i.val - 310, by omega⟩
          ·
            by_cases h32_34 : i.val < 330
            ·
              have hindex : 320 + (i.val - 320) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_32 ⟨i.val - 320, by omega⟩
            ·
              have hindex : 330 + (i.val - 330) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_33 ⟨i.val - 330, by omega⟩
        ·
          by_cases h34_37 : i.val < 350
          ·
            have hindex : 340 + (i.val - 340) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using cache_eq_34 ⟨i.val - 340, by omega⟩
          ·
            by_cases h35_37 : i.val < 360
            ·
              have hindex : 350 + (i.val - 350) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_35 ⟨i.val - 350, by omega⟩
            ·
              have hindex : 360 + (i.val - 360) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_36 ⟨i.val - 360, by omega⟩
    ·
      by_cases h37_50 : i.val < 430
      ·
        by_cases h37_43 : i.val < 400
        ·
          by_cases h37_40 : i.val < 380
          ·
            have hindex : 370 + (i.val - 370) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using cache_eq_37 ⟨i.val - 370, by omega⟩
          ·
            by_cases h38_40 : i.val < 390
            ·
              have hindex : 380 + (i.val - 380) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_38 ⟨i.val - 380, by omega⟩
            ·
              have hindex : 390 + (i.val - 390) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_39 ⟨i.val - 390, by omega⟩
        ·
          by_cases h40_43 : i.val < 410
          ·
            have hindex : 400 + (i.val - 400) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using cache_eq_40 ⟨i.val - 400, by omega⟩
          ·
            by_cases h41_43 : i.val < 420
            ·
              have hindex : 410 + (i.val - 410) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_41 ⟨i.val - 410, by omega⟩
            ·
              have hindex : 420 + (i.val - 420) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_42 ⟨i.val - 420, by omega⟩
      ·
        by_cases h43_50 : i.val < 460
        ·
          by_cases h43_46 : i.val < 440
          ·
            have hindex : 430 + (i.val - 430) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using cache_eq_43 ⟨i.val - 430, by omega⟩
          ·
            by_cases h44_46 : i.val < 450
            ·
              have hindex : 440 + (i.val - 440) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_44 ⟨i.val - 440, by omega⟩
            ·
              have hindex : 450 + (i.val - 450) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_45 ⟨i.val - 450, by omega⟩
        ·
          by_cases h46_50 : i.val < 480
          ·
            by_cases h46_48 : i.val < 470
            ·
              have hindex : 460 + (i.val - 460) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_46 ⟨i.val - 460, by omega⟩
            ·
              have hindex : 470 + (i.val - 470) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_47 ⟨i.val - 470, by omega⟩
          ·
            by_cases h48_50 : i.val < 490
            ·
              have hindex : 480 + (i.val - 480) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_48 ⟨i.val - 480, by omega⟩
            ·
              have hindex : 490 + (i.val - 490) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using cache_eq_49 ⟨i.val - 490, by omega⟩

theorem divisors_eq (n : Nat) : divisors n = divisorScan n := by
  unfold divisors
  split
  · rename_i h
    obtain ⟨i,rfl⟩ := index_form h.1 h.2
    exact cache_eq i
  · rfl

/-- A squarefree integer has no square divisor with base greater than one. -/
def squarefree (q : Nat) : Bool := (divisors q).all fun p => p == 1 || q%(p*p) != 0

/-- Number of distinct primes dividing the quotient. -/
def primeCount (q : Nat) : Nat := ((divisors q).filter fun p => (divisors p).length == 2).length

/-- Exponents with Möbius coefficient +1 in the inversion formula. -/
def positive (n : Nat) : List Nat := (divisors n).filter fun t =>
  squarefree (n/t) && primeCount (n/t)%2 == 0

/-- Exponents with Möbius coefficient -1 in the inversion formula. -/
def negative (n : Nat) : List Nat := (divisors n).filter fun t =>
  squarefree (n/t) && primeCount (n/t)%2 == 1

/-- The Euler totient, counted by reduced residues in [0,n). -/
def totient (n : Nat) : Nat := ((List.range n).filter fun k => k.gcd n == 1).length

private noncomputable def certificate (n : Nat) : Bool :=
  let pos := positive n
  let neg := negative n
  (pos.flatMap divisors).isPerm (n :: neg.flatMap divisors) &&
  decide ((pos ++ neg).Nodup) &&
  (pos ++ neg).all (fun t => 0 < t && t ≤ n && t%2 == 1 && n%t == 0) &&
  decide (pos.sum = totient n + neg.sum)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_0 : ∀ i : Fin 10, certificate (2*(0+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_1 : ∀ i : Fin 10, certificate (2*(10+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_2 : ∀ i : Fin 10, certificate (2*(20+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_3 : ∀ i : Fin 10, certificate (2*(30+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_4 : ∀ i : Fin 10, certificate (2*(40+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_5 : ∀ i : Fin 10, certificate (2*(50+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_6 : ∀ i : Fin 10, certificate (2*(60+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_7 : ∀ i : Fin 10, certificate (2*(70+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_8 : ∀ i : Fin 10, certificate (2*(80+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_9 : ∀ i : Fin 10, certificate (2*(90+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_10 : ∀ i : Fin 10, certificate (2*(100+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_11 : ∀ i : Fin 10, certificate (2*(110+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_12 : ∀ i : Fin 10, certificate (2*(120+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_13 : ∀ i : Fin 10, certificate (2*(130+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_14 : ∀ i : Fin 10, certificate (2*(140+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_15 : ∀ i : Fin 10, certificate (2*(150+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_16 : ∀ i : Fin 10, certificate (2*(160+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_17 : ∀ i : Fin 10, certificate (2*(170+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_18 : ∀ i : Fin 10, certificate (2*(180+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_19 : ∀ i : Fin 10, certificate (2*(190+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_20 : ∀ i : Fin 10, certificate (2*(200+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_21 : ∀ i : Fin 10, certificate (2*(210+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_22 : ∀ i : Fin 10, certificate (2*(220+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_23 : ∀ i : Fin 10, certificate (2*(230+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_24 : ∀ i : Fin 10, certificate (2*(240+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_25 : ∀ i : Fin 10, certificate (2*(250+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_26 : ∀ i : Fin 10, certificate (2*(260+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_27 : ∀ i : Fin 10, certificate (2*(270+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_28 : ∀ i : Fin 10, certificate (2*(280+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_29 : ∀ i : Fin 10, certificate (2*(290+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_30 : ∀ i : Fin 10, certificate (2*(300+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_31 : ∀ i : Fin 10, certificate (2*(310+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_32 : ∀ i : Fin 10, certificate (2*(320+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_33 : ∀ i : Fin 10, certificate (2*(330+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_34 : ∀ i : Fin 10, certificate (2*(340+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_35 : ∀ i : Fin 10, certificate (2*(350+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_36 : ∀ i : Fin 10, certificate (2*(360+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_37 : ∀ i : Fin 10, certificate (2*(370+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_38 : ∀ i : Fin 10, certificate (2*(380+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_39 : ∀ i : Fin 10, certificate (2*(390+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_40 : ∀ i : Fin 10, certificate (2*(400+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_41 : ∀ i : Fin 10, certificate (2*(410+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_42 : ∀ i : Fin 10, certificate (2*(420+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_43 : ∀ i : Fin 10, certificate (2*(430+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_44 : ∀ i : Fin 10, certificate (2*(440+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_45 : ∀ i : Fin 10, certificate (2*(450+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_46 : ∀ i : Fin 10, certificate (2*(460+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_47 : ∀ i : Fin 10, certificate (2*(470+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_48 : ∀ i : Fin 10, certificate (2*(480+i.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem certificates_49 : ∀ i : Fin 10, certificate (2*(490+i.val)+1) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem certificates (i : Fin 500) : certificate (2*(i.val)+1) = true := by
  by_cases h0_50 : i.val < 250
  ·
    by_cases h0_25 : i.val < 120
    ·
      by_cases h0_12 : i.val < 60
      ·
        by_cases h0_6 : i.val < 30
        ·
          by_cases h0_3 : i.val < 10
          ·
            have hindex : 0 + (i.val - 0) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using certificates_0 ⟨i.val - 0, by omega⟩
          ·
            by_cases h1_3 : i.val < 20
            ·
              have hindex : 10 + (i.val - 10) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_1 ⟨i.val - 10, by omega⟩
            ·
              have hindex : 20 + (i.val - 20) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_2 ⟨i.val - 20, by omega⟩
        ·
          by_cases h3_6 : i.val < 40
          ·
            have hindex : 30 + (i.val - 30) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using certificates_3 ⟨i.val - 30, by omega⟩
          ·
            by_cases h4_6 : i.val < 50
            ·
              have hindex : 40 + (i.val - 40) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_4 ⟨i.val - 40, by omega⟩
            ·
              have hindex : 50 + (i.val - 50) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_5 ⟨i.val - 50, by omega⟩
      ·
        by_cases h6_12 : i.val < 90
        ·
          by_cases h6_9 : i.val < 70
          ·
            have hindex : 60 + (i.val - 60) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using certificates_6 ⟨i.val - 60, by omega⟩
          ·
            by_cases h7_9 : i.val < 80
            ·
              have hindex : 70 + (i.val - 70) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_7 ⟨i.val - 70, by omega⟩
            ·
              have hindex : 80 + (i.val - 80) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_8 ⟨i.val - 80, by omega⟩
        ·
          by_cases h9_12 : i.val < 100
          ·
            have hindex : 90 + (i.val - 90) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using certificates_9 ⟨i.val - 90, by omega⟩
          ·
            by_cases h10_12 : i.val < 110
            ·
              have hindex : 100 + (i.val - 100) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_10 ⟨i.val - 100, by omega⟩
            ·
              have hindex : 110 + (i.val - 110) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_11 ⟨i.val - 110, by omega⟩
    ·
      by_cases h12_25 : i.val < 180
      ·
        by_cases h12_18 : i.val < 150
        ·
          by_cases h12_15 : i.val < 130
          ·
            have hindex : 120 + (i.val - 120) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using certificates_12 ⟨i.val - 120, by omega⟩
          ·
            by_cases h13_15 : i.val < 140
            ·
              have hindex : 130 + (i.val - 130) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_13 ⟨i.val - 130, by omega⟩
            ·
              have hindex : 140 + (i.val - 140) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_14 ⟨i.val - 140, by omega⟩
        ·
          by_cases h15_18 : i.val < 160
          ·
            have hindex : 150 + (i.val - 150) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using certificates_15 ⟨i.val - 150, by omega⟩
          ·
            by_cases h16_18 : i.val < 170
            ·
              have hindex : 160 + (i.val - 160) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_16 ⟨i.val - 160, by omega⟩
            ·
              have hindex : 170 + (i.val - 170) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_17 ⟨i.val - 170, by omega⟩
      ·
        by_cases h18_25 : i.val < 210
        ·
          by_cases h18_21 : i.val < 190
          ·
            have hindex : 180 + (i.val - 180) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using certificates_18 ⟨i.val - 180, by omega⟩
          ·
            by_cases h19_21 : i.val < 200
            ·
              have hindex : 190 + (i.val - 190) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_19 ⟨i.val - 190, by omega⟩
            ·
              have hindex : 200 + (i.val - 200) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_20 ⟨i.val - 200, by omega⟩
        ·
          by_cases h21_25 : i.val < 230
          ·
            by_cases h21_23 : i.val < 220
            ·
              have hindex : 210 + (i.val - 210) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_21 ⟨i.val - 210, by omega⟩
            ·
              have hindex : 220 + (i.val - 220) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_22 ⟨i.val - 220, by omega⟩
          ·
            by_cases h23_25 : i.val < 240
            ·
              have hindex : 230 + (i.val - 230) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_23 ⟨i.val - 230, by omega⟩
            ·
              have hindex : 240 + (i.val - 240) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_24 ⟨i.val - 240, by omega⟩
  ·
    by_cases h25_50 : i.val < 370
    ·
      by_cases h25_37 : i.val < 310
      ·
        by_cases h25_31 : i.val < 280
        ·
          by_cases h25_28 : i.val < 260
          ·
            have hindex : 250 + (i.val - 250) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using certificates_25 ⟨i.val - 250, by omega⟩
          ·
            by_cases h26_28 : i.val < 270
            ·
              have hindex : 260 + (i.val - 260) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_26 ⟨i.val - 260, by omega⟩
            ·
              have hindex : 270 + (i.val - 270) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_27 ⟨i.val - 270, by omega⟩
        ·
          by_cases h28_31 : i.val < 290
          ·
            have hindex : 280 + (i.val - 280) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using certificates_28 ⟨i.val - 280, by omega⟩
          ·
            by_cases h29_31 : i.val < 300
            ·
              have hindex : 290 + (i.val - 290) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_29 ⟨i.val - 290, by omega⟩
            ·
              have hindex : 300 + (i.val - 300) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_30 ⟨i.val - 300, by omega⟩
      ·
        by_cases h31_37 : i.val < 340
        ·
          by_cases h31_34 : i.val < 320
          ·
            have hindex : 310 + (i.val - 310) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using certificates_31 ⟨i.val - 310, by omega⟩
          ·
            by_cases h32_34 : i.val < 330
            ·
              have hindex : 320 + (i.val - 320) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_32 ⟨i.val - 320, by omega⟩
            ·
              have hindex : 330 + (i.val - 330) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_33 ⟨i.val - 330, by omega⟩
        ·
          by_cases h34_37 : i.val < 350
          ·
            have hindex : 340 + (i.val - 340) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using certificates_34 ⟨i.val - 340, by omega⟩
          ·
            by_cases h35_37 : i.val < 360
            ·
              have hindex : 350 + (i.val - 350) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_35 ⟨i.val - 350, by omega⟩
            ·
              have hindex : 360 + (i.val - 360) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_36 ⟨i.val - 360, by omega⟩
    ·
      by_cases h37_50 : i.val < 430
      ·
        by_cases h37_43 : i.val < 400
        ·
          by_cases h37_40 : i.val < 380
          ·
            have hindex : 370 + (i.val - 370) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using certificates_37 ⟨i.val - 370, by omega⟩
          ·
            by_cases h38_40 : i.val < 390
            ·
              have hindex : 380 + (i.val - 380) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_38 ⟨i.val - 380, by omega⟩
            ·
              have hindex : 390 + (i.val - 390) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_39 ⟨i.val - 390, by omega⟩
        ·
          by_cases h40_43 : i.val < 410
          ·
            have hindex : 400 + (i.val - 400) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using certificates_40 ⟨i.val - 400, by omega⟩
          ·
            by_cases h41_43 : i.val < 420
            ·
              have hindex : 410 + (i.val - 410) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_41 ⟨i.val - 410, by omega⟩
            ·
              have hindex : 420 + (i.val - 420) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_42 ⟨i.val - 420, by omega⟩
      ·
        by_cases h43_50 : i.val < 460
        ·
          by_cases h43_46 : i.val < 440
          ·
            have hindex : 430 + (i.val - 430) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using certificates_43 ⟨i.val - 430, by omega⟩
          ·
            by_cases h44_46 : i.val < 450
            ·
              have hindex : 440 + (i.val - 440) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_44 ⟨i.val - 440, by omega⟩
            ·
              have hindex : 450 + (i.val - 450) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_45 ⟨i.val - 450, by omega⟩
        ·
          by_cases h46_50 : i.val < 480
          ·
            by_cases h46_48 : i.val < 470
            ·
              have hindex : 460 + (i.val - 460) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_46 ⟨i.val - 460, by omega⟩
            ·
              have hindex : 470 + (i.val - 470) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_47 ⟨i.val - 470, by omega⟩
          ·
            by_cases h48_50 : i.val < 490
            ·
              have hindex : 480 + (i.val - 480) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_48 ⟨i.val - 480, by omega⟩
            ·
              have hindex : 490 + (i.val - 490) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using certificates_49 ⟨i.val - 490, by omega⟩

private theorem cert {n : Nat} (odd : n%2=1) (limit : n≤999) : certificate n = true := by
  obtain ⟨i,rfl⟩ := index_form odd limit
  exact certificates i

private theorem expanded_perm {n : Nat} (odd : n%2=1) (limit : n≤999) :
    ((positive n).flatMap divisors).Perm (n :: (negative n).flatMap divisors) := by
  have h := cert odd limit
  simp only [certificate,Bool.and_eq_true] at h
  exact List.isPerm_iff.mp h.1.1.1

theorem indices_spec {n : Nat} (odd : n%2=1) (limit : n≤999) :
    (positive n ++ negative n).Nodup ∧ ∀ t ∈ positive n ++ negative n,
      0 < t ∧ t ≤ n ∧ t%2=1 ∧ t∣n := by
  have h := cert odd limit
  simp only [certificate,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    beq_iff_eq] at h
  refine ⟨h.1.1.2,?_⟩
  intro t ht
  obtain ⟨⟨⟨hp,hle⟩,ho⟩,hd⟩ := h.1.2 t ht
  exact ⟨hp,hle,ho,Nat.dvd_iff_mod_eq_zero.mpr hd⟩

theorem degree_balance {n : Nat} (odd : n%2=1) (limit : n≤999) :
    (positive n).sum = totient n + (negative n).sum := by
  have h := cert odd limit
  simp only [certificate,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.2

private theorem perm_prod {xs ys : List Nat} (h : xs.Perm ys) : xs.prod = ys.prod := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [List.prod_cons,ih]
  | swap x y zs => simp only [List.prod_cons]; ac_rfl
  | trans _ _ ih jh => exact ih.trans jh

private theorem expand (f : Nat → Nat) (ts : List Nat) :
    (ts.map (fun t => ((divisors t).map f).prod)).prod = ((ts.flatMap divisors).map f).prod := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons,List.prod_cons,List.flatMap_cons,List.map_append,
      List.prod_append,ih]

/-- The formal Möbius inversion identity, prior to any choice of polynomial factors. -/
theorem inverse_product (f : Nat → Nat) {n : Nat} (odd : n%2=1) (limit : n≤999) :
    ((positive n).map (fun t => ((divisors t).map f).prod)).prod =
      f n * ((negative n).map (fun t => ((divisors t).map f).prod)).prod := by
  rw [expand,expand]
  exact perm_prod ((expanded_perm odd limit).map f)

private theorem map_agrees {f g : Nat → Nat} (xs : List Nat) (hf : ∀ t ∈ xs, f t = g t) :
    xs.map f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    have hh := hf t (List.mem_cons_self ..)
    have ht := ih (fun s hs => hf s (List.mem_cons_of_mem _ hs))
    simp only [List.map_cons,hh,ht]

/-- Substitute the odd cyclotomic divisor factorization of each A^t+1. -/
theorem factor_identity (A : Nat) (f : Nat → Nat) {n : Nat} (odd : n%2=1) (limit : n≤999)
    (hf : ∀ t ∈ positive n ++ negative n, ((divisors t).map f).prod = A^t+1) :
    ((positive n).map (fun t => A^t+1)).prod = f n * ((negative n).map (fun t => A^t+1)).prod := by
  have h := inverse_product f odd limit
  have pos : (positive n).map (fun t => ((divisors t).map f).prod) =
      (positive n).map (fun t => A^t+1) := map_agrees _
        fun t ht => hf t (List.mem_append_left _ ht)
  have neg : (negative n).map (fun t => ((divisors t).map f).prod) =
      (negative n).map (fun t => A^t+1) := map_agrees _
        fun t ht => hf t (List.mem_append_right _ ht)
  simpa only [pos,neg] using h

end MultiSectorCoefficientIdentity
