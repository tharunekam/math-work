/** Check physical points which are present in every surviving right-hand word. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {exactCap23} from './raw_split.mjs';
import {matrixColumns} from './matrix_cover.mjs';
import {popcount} from './prefix_maxima.mjs';

function propagatedMatrix(demand,bank,cap,width) {
  const memo=new Map(),low=Array.from({length:46},(_,n)=>(1n<<BigInt(n))-1n);
  function common(c){
    let out=memo.get(c);if(out!==undefined)return out;
    out=0n;for(let j=0;j<45;j++)if((c & bank.col[j])===c)out|=1n<<BigInt(j+45);
    if(memo.size>16384)memo.clear();memo.set(c,out);return out;
  }
  let nodes=0,intersections=0,atRank=0,atCross=0,blocked=0,commonComputations=0,learned=0;
  function search(n,chosen,forbidden,need,candidates,shared,refresh){
    nodes++;
    if(!candidates){atCross++;return;}
    if(!need)throw Error('feasible pair '+chosen+' at demand '+demand);
    if(refresh)shared=common(candidates);
    if(shared && refresh){
      commonComputations++;
      const known=chosen|shared;let derived=0n;
      for(let d=1n;d<=29n;d++){derived|=(known>>d)&(known>>(2n*d))&(known>>(3n*d));}
      if(derived&low[n]&~forbidden)learned++;
      forbidden|=derived&low[n];
    }
    const avail=Number(low[n]&~forbidden), unit=2**width;
    let room=0,v=avail;while(v){room+=cap[v%unit];v=Math.floor(v/unit);}
    if(room<need){atRank++;return;}
    const j=n-1,bit=1n<<BigInt(j);
    search(j,chosen,forbidden,need,candidates,shared,false);
    if(forbidden&bit){blocked++;return;}
    const active=chosen|bit,vsel=Number(active),lo=vsel|0,hi=Math.floor(vsel/2**32);
    let remain=candidates;
    for(const [l,h,bad] of bank.rules[j])if((l&lo)===l&&(h&hi)===h){intersections++;remain&=~bad;if(!remain)break;}
    let bans=forbidden;
    if(remain)for(let d=1;j-d>=0&&j+2*d<45;d++)if(((active>>BigInt(j+d))&1n)&&((active>>BigInt(j+2*d))&1n))bans|=1n<<BigInt(j-d);
    search(j,active,bans,need-1,remain,shared,remain!==candidates||!!shared);
  }
  search(45,0n,0n,demand,bank.all,0n,true);
  return {demand,nodes,intersections,atRank,atCross,blocked,commonComputations,learned};
}

function tails(k){
  const words=[];
  for(let w=0;w<2**23;w++)if(popcount(w)===k && ![1,2,3,4,5,6,7].some(d=>w & (w>>>d) & (w>>>(2*d)) & (w>>>(3*d))))words.push(w);
  return words;
}
export {propagatedMatrix};
if(process.argv[1]===fileURLToPath(import.meta.url)){
  const receipt=JSON.parse(readFileSync(new URL('matrix/common-sites-68.json',import.meta.url)));
  const cap=exactCap23();
  for(const k of [14,13,12]){
    const ws=tails(k),bank=matrixColumns(ws);
    assert.equal(ws.length,receipt.input_classes[k]);
    for(const width of [12,23]){
      const answer=propagatedMatrix(({14:19,13:21,12:22})[k],bank,cap,width);
      assert.deepEqual(answer,receipt.strengthened[k+'/'+width]);
    }
  }
}
