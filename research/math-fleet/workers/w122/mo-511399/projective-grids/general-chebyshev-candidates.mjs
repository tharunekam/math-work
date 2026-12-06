import {pathToFileURL} from 'node:url';
import {root, unit} from './complete-three-fibers.mjs';

export function generalCandidates() {
  const gcd = (a,b) => { while(b) [a,b]=[b,a%b]; return a; };
  const candidates = new Map();
  const stats = {Bmin:3,Bmax:64,powerLimit:32,digitLimit:120,congruent:0,tooLarge:0};
  for (let B=3n; B<=64n; B++) {
    const a = B%2n ? 1n : B%4n===0n ? 4n : 8n;
    const D=B*B-3n,h=(B*B-4n)/a,u=B*(B-2n)/a,v=B*(B+2n)/a,A=B*h;
    const [P,Q] = unit(D);
    for (const sign of [1n,-1n]) {
      let t=B,z=sign;
      for (let power=1; power<=32; power++) {
        [t,z]=[P*t+D*Q*z,Q*t+P*z];
        if ((t-B)%A) continue;
        const b=(t-B)/A;
        if (b<=0n || b===a) continue;
        stats.congruent++;
        const c=A*A*b**3n+3n*B*A*b*b+3n*(B*B-1n)*b+a;
        const scale=gcd(a,b);
        const abc=[a,b,c].map(x=>x/scale).sort((x,y)=>x<y?-1:1);
        if (abc[2].toString().length>120) { stats.tooLarge++; continue; }
        if (t*t-D*z*z!==3n) throw Error('Pell norm');
        if ((c-a-b)%(a*b)) throw Error('Regular input integrality');
        const marks=[u,h,v,(c-a-b)/(a*b)].map(x=>x*scale);
        for (const x of marks) {
          const value=abc.reduce((product,a)=>product*(1n+a*x),1n);
          if (root(value)**2n!==value) throw Error('Constructive square identity');
        }
        candidates.set(abc.join(','),{B:String(B),a:String(a),seedSign:String(sign),power,
          scale:String(scale),abc:abc.map(String),fixed:[u,h,v].map(x=>String(x*scale)),
          marks:marks.map(String),t:String(t),z:String(z)});
      }
    }
  }
  const rows=[...candidates.values()].sort((a,b)=>a.abc[2].length-b.abc[2].length||a.abc[2].localeCompare(b.abc[2]));
  return {stats,rows};
}

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  console.log(JSON.stringify(generalCandidates()));
}
