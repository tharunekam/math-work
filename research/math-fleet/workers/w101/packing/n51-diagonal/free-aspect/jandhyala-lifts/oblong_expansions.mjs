export function oblongExpansions(rules,n,maximum) {
  const groups=Array.from({length:maximum+1},()=>[]);
  const height=mask=>mask.toString(2).length;
  const labels=mask=>{const out=[];while(mask){const bit=mask&-mask;out.push(height(bit));mask^=bit;}return out;};
  for(const [p,h] of rules){if(p>maximum)continue;const l=labels(BigInt('0x'+h));if(l.at(-1)>=p)throw Error('Nondescending replacement');groups[p].push(l);}
  const alternatives=[[]],original=[],measure=[];let tests=0;
  const expand=(parts,visit)=>{
    const sets=parts.map(k=>alternatives[k]);if(sets.some(s=>!s||!s.length))return;
    sets.sort((a,b)=>a.length-b.length);
    function combine(i,used){if(i===sets.length){visit(used);return;}for(const m of sets[i]){tests++;if(!(used&m))combine(i+1,used|m);}}
    combine(0,0n);
  };
  for(let p=1;p<=maximum;p++){
    const found=new Set();if(p<=n)found.add(1n<<BigInt(p-1));
    let viable=0;for(const children of groups[p]){if(children.every(k=>alternatives[k].length)){viable++;expand(children,x=>found.add(x));}}
    alternatives[p]=[...found];original[p]=groups[p];measure.push([p,groups[p].length,viable,found.size,tests]);
  }
  return {alternatives,original,measure,expand};
}
