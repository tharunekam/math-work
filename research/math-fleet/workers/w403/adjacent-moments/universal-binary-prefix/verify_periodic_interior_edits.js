"use strict";

function verifyInteriorEdits() {
  const B=128n, base=B*B, D=693547n, K=-2241400n;
  const inverseD=(()=>{for(let i=1n;i<base;i+=2n)if(D*i%base===1n)return i;throw Error("inverse");})();
  function check(ok,msg) {if(!ok)throw new Error(msg);}
  function mod(x,m){return (x%m+m)%m;}
  function pc(x){return x.toString(2).split("1").length-1;}
  function scatter(x){let acc=0n,w=1n;while(x){if(x&1n)acc+=w;x>>=1n;w<<=2n;}return acc;}
  function original(j){return j<0?0:Number((59n>>BigInt(j%7))&1n);}
  function bitLevel(x){let t=0;while(x){x/=base;t++;}return t;}
  function distance(s){return s>0n?s:(s< -D?-D-s:0n);}
  function setup(edits) {
    const sorted=[...new Set(edits)].sort((a,b)=>a-b), flips=new Set(sorted);
    const changed=j=>j<0?0:original(j)^Number(flips.has(j));
    const affectedEnd=sorted.length?sorted[sorted.length-1]+10:10;
    let oldCarry=0,newCarry=0,nChanged=0;
    const atoms=[];
    for(let j=0;j<=affectedEnd;j++){
      const old=original(j)+original(j-1)+oldCarry, updated=changed(j)+changed(j-1)+newCarry;
      oldCarry=old>>1;newCarry=updated>>1;
      const change=(updated&1)-(old&1);
      if(change) {
        nChanged++;
        check([0,1,2,3,4].some(d=>flips.has(j-d)),"unpredicted linear-word bit");
        atoms.push([2*j,BigInt(change)*D]);
      }
    }
    check(oldCarry===newCarry && nChanged<=5*sorted.length,"carry stabilization");
    const signed=sorted.map(j=>[j,1-2*original(j)]);
    for(let i=0;i<signed.length;i++) {
      const [j,sign]=signed[i], s=BigInt(sign);
      atoms.push([2*j,-6n*s*D],[j,354n*s*(D/127n)],[2*j,-3n*D]);
      for(let v=0;v<i;v++)atoms.push([j+signed[v][0],-6n*s*BigInt(signed[v][1])*D]);
    }
    const N=(sorted.length*sorted.length+15*sorted.length)/2;
    check(atoms.length<=N,"atom count");
    const grouped=new Map();
    for(const [position,numerator] of atoms) {
      const block=Math.floor(position/14);
      const increment=numerator*(1n<<BigInt(position%14));
      check(bitLevel(increment<0n?-increment:increment)<=3 && increment%127n===0n,"atom charge");
      grouped.set(block,(grouped.get(block)||0n)+increment);
    }
    return {sorted,atoms,grouped,N};
  }
  function test(m,edits,direct) {
    const {sorted,atoms,grouped,N}=setup(edits);
    const k=sorted.length, blocks=Math.floor(m/2);
    check(!sorted.length || sorted[k-1]<7*m,"edit past core");
    let state=K, nonstationary=0, dirty=0, fullCycles=0, segmentBlocks=0, segmentOnes=0, ones=0;
    for(let j=0;j<blocks;j++) {
      const increment=grouped.get(j)||0n, before=state+increment, outside=distance(before)>0n;
      if(increment!==0n)dirty++;
      if(outside)nonstationary++;
      check(before%127n!==0n,"lost denominator");
      const digit=mod(before*inverseD,base);
      state=(before-D*digit)/base;
      check(distance(state)<=distance(before)/base,"distance contraction");
      const setBits=pc(digit);
      ones+=setBits;
      if(increment!==0n || outside) {
        segmentBlocks=0;segmentOnes=0;
      } else {
        segmentBlocks++;segmentOnes+=setBits;
        if(segmentBlocks===127) {
          check(segmentOnes>=882,"stationary bit population");
          fullCycles++;segmentBlocks=0;segmentOnes=0;
        }
      }
    }
    if(m%2) {
      state+=grouped.get(blocks)||0n;
      ones+=pc(mod(state*inverseD,B));
    }
    check(nonstationary<=2+3*N && dirty<=N,"potential or dirty bound");
    check(127*fullCycles>=blocks-130*N-128,"stationary coverage");
    check(ones>=3*m-780*N-771,"announced lower bound");
    if(direct) {
      const U=1n<<BigInt(7*m);
      let a=59n*(U-1n)/127n;
      for(const j of sorted)a^=1n<<BigInt(j);
      const d=scatter(3n*a)-6n*scatter(a)-3n*a*a;
      let assembled=K;
      for(const [position,numerator] of atoms)assembled+=numerator*(1n<<BigInt(position));
      check(mod(d*D-assembled,U)===0n,"exact perturbation identity");
      check(ones===pc(mod(d,U)),"direct finite quadratic popcount");
    }
    if(m>=3000*(k+1)**2)check(ones>=2*m+6*k+3,"core separation bound");
    if(m>=6000*(k+1)**2)check(2*ones>=5*m,"wide separation bound");
    return {m,k,atoms:atoms.length,dirty,nonstationary,fullCycles,ones};
  }
  let cases=0;
  let rng=4171;
  function random(bound){rng=(1664525*rng+1013904223)>>>0;return rng%bound;}
  for(let m=1;m<=40;m++)for(let sample=0;sample<12;sample++){
    const changes=[];
    for(let i=0;i<sample;i++)changes.push(random(7*m));
    test(m,changes,true);cases++;
  }
  const large=[test(6000,[],false),test(24000,[127],false),test(54000,[102,315101],false),
    test(96000,[0,233333,570127],false),test(150000,[0,1,1049998,1049999],false)];
  return {directFiniteCases:cases,large,stationaryMinimumPerCycle:882,stationaryBlocksPerCycle:127};
}

console.log(JSON.stringify(verifyInteriorEdits(),null,2));
