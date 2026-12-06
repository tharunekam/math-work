'use strict';
// The independent recurrence changes the full moment by inserting one actual mark.
// The four-bit formula is computed separately by elementary subset convolution.
function verifyWordTransform() {
  let state = 602212;
  function random(n) {
    state = (Math.imul(1664525, state) + 1013904223) >>> 0;
    return state % n;
  }
  const out = {examples:0, coefficients:0, exactSubsetChecks:0, topSpeedCases:0, upperBitTests:0};
  function one(marks,num,den,D,top) {
    const F=Array.from({length:D+1},(_,g)=>Math.ceil(num*g/den));
    const drops=Array.from({length:D+1},(_,a)=>Array.from({length:D+1-a},(_,b)=>F[a]+F[b]-F[a+b]));
    function table() {
      return Array.from({length:17},()=>{const p=new Uint8Array(D+1); p[0]=1;return p});
    }
    function insert(Q,s,h) {
      for(let d=1;d<16;d++)for(let i=0;i+s<=D;i++)
        Q[d][i+s]=(Q[d][i+s]+d*(Q[d+1][i]<<(h+drops[s][i])))&15;
    }
    const O=table(),B=table(),es=Array.from({length:4},()=>new Uint8Array(D+1));
    es[0][0]=1;
    for(const [s,h] of marks) {
      insert(O,s,h);
      for(let k=3;k>=1;k--)for(let i=0;i+s<=D;i++)
        es[k][i+s]=(es[k][i+s]+(es[k-1][i]<<(h+drops[s][i])))&15;
    }
    if(marks.length<=12) {
      const exact=Array(D+1).fill(0n);
      for(let mask=0;mask<(1<<marks.length);mask++) {
        let g=0,n=0,e=0,f=1n;
        for(let i=0;i<marks.length;i++)if(mask&(1<<i)) {
          n++;f*=BigInt(n);g+=marks[i][0];e+=F[marks[i][0]]+marks[i][1];
        }
        if(g<=D)exact[g]+=f<<BigInt(e);
      }
      for(let g=0;g<=D;g++){
        if((exact[g]&((1n<<BigInt(F[g]))-1n))!==0n||
           Number((exact[g]>>BigInt(F[g]))&15n)!==O[1][g])throw Error('raw integer moment');
        out.exactSubsetChecks++;
      }
    }
    const correction=new Uint8Array(D+1);
    for(let i=0;i<=D;i++)if((es[1][i]+es[2][i]+es[3][i])&1)
      for(let j=0;i+j<=D;j++)if(drops[i][j]===0&&((es[1][j]+es[2][j])&1))
        correction[i+j]^=1;
    const predicted=Array.from({length:D+1},(_,g)=>
      (11*(es[1][g]+6*es[2][g]+10*es[3][g]+8*correction[g]))&15);
    for(let g=0;g<=D;g++) {
      let mask=0;
      for(let h=0;h<4;h++) {
        if((O[1][g]-B[3][g])&(1<<h)){insert(B,g,h);mask+=1<<h;}
      }
      if(mask!==predicted[g]||O[1][g]!==B[3][g])throw Error('mask mismatch');
      out.coefficients++;
    }
    if(top) {
      const [a,b,c]=top;
      if(predicted[2*a+2*b+c]!==8)throw Error('mandatory upper coefficient');
      out.topSpeedCases++;
      if(!predicted[a+b+c]||!(predicted[a+b+c]&2))throw Error('mandatory lower coefficient');
      out.upperBitTests+=2;
    }
    out.examples++;
  }
  for(let i=0;i<500;i++) {
    const D=19+random(27), den=1+random(7),num=random(2*den+1), set=new Set(),n=3+random(12);
    while(set.size<n) {
      const s=random(13),h=random(4);
      if(s||h)set.add(s+' '+h);
      // The generator's low two bits are periodic: advance before the next pair.
      random(17);
    }
    one([...set].map(x=>x.split(' ').map(Number)),num,den,D,null);
  }
  for(let i=0;i<300;i++) {
    const den=1+random(4), num=random(2*den+1);
    const p=2+random(3),q=p+1+random(3),r=q+1+random(3);
    const c=den*p,b=den*q,a=den*r,D=2*a+2*b+c;
    const set=new Set([c+' 0',b+' 0',a+' 0']);
    for(let j=0;j<15;j++){
      const s=[a,b,c,random(c)][random(4)],h=random(4);
      if(s||h)set.add(s+' '+h);
    }
    one([...set].map(x=>x.split(' ').map(Number)),num,den,D,[a,b,c]);
  }
  return out;
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(verifyWordTransform(),null,2));
