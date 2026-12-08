import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function bitWalkVariant(source, theorem) {
  const oldStart=source.indexOf("def bitMask : List ℕ"), oldEnd=source.indexOf("def intersection :",oldStart);
  if(oldStart<0||oldEnd<0)throw Error("Source lost original bitMask block");
  let out=source.slice(0,oldStart)+source.slice(oldEnd);
  const start=out.indexOf("/-- Read the highest set bit"), end=out.indexOf("def headMasks",start);
  if(start<0||end<0) throw Error("Source lost original bitmap scanner");
  out=out.slice(0,start)+theorem+
    "def verified (r : ℕ) : Bool :=\n  checkSetBits (fun t => SierpinskiFiniteRange17.good (r+stride*t)) 32 (bitmap r)\n\n"+out.slice(end);
  const rec=out.indexOf("  have hv : bitmap r = bitMask (positions r)"), next=out.indexOf("lemma scan_sound",rec);
  if(rec<0||next<0)throw Error("Source lost original scanner soundness argument");
  return out.slice(0,rec)+"  have hchecked : checkSetBits (fun i => SierpinskiFiniteRange17.good (r+stride*i)) 32 (bitmap r) = true := hc\n  have hg := checkSetBits_sound hchecked hb\n  simpa only [← heq] using hg\n\n"+out.slice(next);
}
const input=readFileSync(process.argv[2]);
const digest=createHash('sha1').update('blob '+input.length+'\0').update(input).digest('hex');
if(digest!=='26266e5b14fbd78260401c42014356f39f40b8d5')throw Error('Expected verified grouped-dispatch original');
const module=readFileSync(process.argv[3],'utf8');
const proof=module.slice(module.indexOf('/-- Test each set bit'),module.indexOf('end SierpinskiBitmapRange17'));
writeFileSync(process.argv[4],bitWalkVariant(input.toString('utf8'),proof));
