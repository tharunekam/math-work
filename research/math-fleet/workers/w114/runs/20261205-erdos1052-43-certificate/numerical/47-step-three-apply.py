"""Stage optional fourth-power stepping in the two zero-three 47 proposal queues."""
import argparse
import importlib.util
from pathlib import Path

def once(src,old,new):
    if src.count(old)!=1:
        raise ValueError("Expected exactly one source match: "+old)
    return src.replace(old,new)

def build(dev, hint_file, use_hint):
    spec=importlib.util.spec_from_file_location("price_hint",Path(__file__).with_name("47-price-hint-apply.py"))
    hint=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(hint)
    out=hint.patchfiles(dev,hint_file)
    if not use_hint:
        out["ZeroThree"]=(dev/"ZeroThree.lean").read_text()
        out["Stream47"]=out["Stream47"].replace("priceHint47","compositeTest")
    prices=out["CompactPrices"]
    prices=once(prices,"private def collectGroups (z","private def collectGroups (leap : Bool) (z")
    prices=prices.replace("collectGroups z H target lo", "collectGroups leap z H target lo")
    prices=once(prices,"let q := (if lower ≤ z then 2*lower else lower)-1",
                "let initial := (if lower ≤ z then 2*lower else lower)-1\n      let q := if leap && initial%3==0 then 2*initial+1 else initial")
    prices=once(prices,"private def priceLoop (classify : ℕ → Bool) (xs",
                "private def priceLoop (classify : ℕ → Bool) (leap : Bool) (xs")
    prices=prices.replace("priceLoop classify xs","priceLoop classify leap xs")
    prices=once(prices,"let q := 2*g.q+1","let q := if leap then 4*g.q+3 else 2*g.q+1")
    prices=once(prices,"def recoverPricesUsing (classify : ℕ → Bool) (xs",
                "def recoverPricesUsing (classify : ℕ → Bool) (skipThird : Bool) (xs")
    prices=once(prices,"  let target := 2*scale\n  let lo","  let leap := skipThird && 3<z && xs.all (fun f => f%3 != 0)\n  let target := 2*scale\n  let lo")
    prices=once(prices,"abbrev recoverPrices := recoverPricesUsing compositeTest",
                "abbrev recoverPrices := recoverPricesUsing compositeTest false")
    out["CompactPrices"]=prices
    deg=out["DegreeCutoff"]
    deg=once(deg,"private def initial (b H","private def initial (leap : Bool) (b H")
    deg=deg.replace("initial b H ","initial leap b H ")
    deg=once(deg,"let q := firstAbove b p","let q0 := firstAbove b p\n    let q := if leap && q0%3==0 then 2*q0+1 else q0")
    deg=once(deg,"private def seek (classify : ℕ → Bool) (H","private def seek (classify : ℕ → Bool) (leap : Bool) (H")
    deg=deg.replace("seek classify H","seek classify leap H")
    deg=once(deg,"let next := 2*q+1","let next := if leap then 4*q+3 else 2*q+1")
    deg=once(deg,"def cutoffAfterUsing (classify : ℕ → Bool) (b","def cutoffAfterUsing (classify : ℕ → Bool) (skipThird : Bool) (b")
    deg=once(deg,"  if degree=0 then b+1","  let leap := skipThird && c==0 && 3<b && xs.all (fun f => f%3 != 0)\n  if degree=0 then b+1")
    deg=once(deg,"abbrev cutoffAfter := cutoffAfterUsing ZeroThree.compositeTest",
             "abbrev cutoffAfter := cutoffAfterUsing ZeroThree.compositeTest false")
    out["DegreeCutoff"]=deg
    st=out["Stream47"]
    st=once(st,"else compositeTest) b c H (tag-2) xs","else compositeTest) true b c H (tag-2) xs")
    st=once(st,"recoverPricesUsing "+("priceHint47" if use_hint else "compositeTest")+" xs",
            "recoverPricesUsing "+("priceHint47" if use_hint else "compositeTest")+" true xs")
    if not use_hint:
        st=once(st,"(if c=0 then compositeTest else compositeTest)","compositeTest")
    out["Stream47"]=st
    return out

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("development",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--with-hint",action="store_true")
    p.add_argument("--hint",type=Path,default=Path(__file__).with_name("47-price-hint.lean"))
    args=p.parse_args()
    args.output.mkdir(parents=True,exist_ok=True)
    for name,src in build(args.development,args.hint,args.with_hint).items():
        (args.output/(name+".lean")).write_text(src)
