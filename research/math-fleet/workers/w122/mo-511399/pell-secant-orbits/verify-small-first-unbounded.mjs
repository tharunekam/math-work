import { readFileSync } from 'node:fs';

function verifySmallFirst(limit,records) {
  function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a; }

  // Sieve squarefreeness only for divisors actually encountered.
  const tested = new Map([[1,true]]);
  function isSquarefree(n) {
    if (tested.has(n)) return tested.get(n);
    let result=true;
    for (let p=2;p*p<=n;p++) if(n%(p*p)===0) { result=false; break; }
    tested.set(n,result);
    return result;
  }
  function divisors(n) {
    const out=[];
    for(let a=1;a*a<=n;a++) if(n%a===0) {
      out.push(a);
      if(a!==n/a) out.push(n/a);
    }
    return out;
  }
  const units=new Map([[1,null]]);
  function fundamental(d) {
    if(units.has(d)) return units.get(d);
    const root=Math.floor(Math.sqrt(d));
    let offset=0,den=1,term=root,len=0;
    let prevX=0n,x=1n,prevY=1n,y=0n;
    for(;;) {
      [prevX,x]=[x,BigInt(term)*x+prevX];
      [prevY,y]=[y,BigInt(term)*y+prevY];
      len++;
      offset=den*term-offset;
      den=(d-offset*offset)/den;
      term=Math.floor((root+offset)/den);
      if(den===1) break;
    }
    const norm=x*x-BigInt(d)*y*y;
    if(norm!==(len%2?-1n:1n)) throw Error('Continued fraction mismatch');
    const value=len%2?x:null;
    units.set(d,value);
    return value;
  }

  function reducedTraces(x,m) {
    x=Number(x%BigInt(m));
    const d=(1+x*x)%m;
    function multiply(a,b) {
      return [(a[0]*b[0]+d*a[1]%m*b[1])%m,(a[0]*b[1]+a[1]*b[0])%m];
    }
    const base=[x,1],step=multiply(base,base),orbit=[];
    let value=base;
    do {
      orbit.push(value[0]);
      value=multiply(value,step);
      if(orbit.length>8*m+4) throw Error('Period exceeds certificate range');
    } while(value[0]!==base[0]||value[1]!==base[1]);
    for(let length=1;length<=orbit.length;length++) {
      if(orbit.length%length===0 && orbit.every((v,i)=>v===orbit[i%length]))
        return orbit.slice(0,length);
    }
    throw Error('No trace period');
  }
  const proofs=new Map(records.map(r=>[r[0]+','+r[1],r]));
  const counts={firstInputs:limit,rankZero:0,noNegativeUnit:0,parity:0,singleModulus:0,indexSieve:0};
  for(let u=1;u<=limit;u++){
    const n=1+u*u,possible=divisors(n).filter(isSquarefree);
    const e=possible.find(d=>Number.isInteger(Math.sqrt(n/d)));
    if(!e) throw Error('No square class');
    for(const f of possible){
      const x=fundamental(f);
      if(x===null){counts.noNegativeUnit++;continue}
      if(u===1 && f===2){counts.rankZero++;continue} // rank-zero argument in the accompanying proof
      if(Number(x%2n)!==u%2){counts.parity++;continue}
      const row=proofs.get(u+','+f);
      if(!row) throw Error('Missing certificate '+[u,f]);
      const [,,size,moduli]=row,g=gcd(e,f),D=e/g*(f/g);
      if(!Number.isSafeInteger(size)||size<1||size>720720||!moduli.length) throw Error('Invalid index modulus');
      const tests=moduli.map(m=>{
        if(!Number.isSafeInteger(m)||m<2||m>1500) throw Error('Invalid square modulus');
        const good=new Set();
        for(let z=0;z<m;z++) good.add((D%m)*(z*z%m)%m);
        return reducedTraces(x,m).map(v=>good.has((1+(u%m)*v)%m));
      });
      if(size===1){
        if(tests.length!==1||tests[0].some(Boolean)) throw Error('Invalid single modulus');
        counts.singleModulus++;
      } else {
        if(tests.some(test=>size%test.length!==0)) throw Error('Incomplete periods');
        for(let i=0;i<size;i++) if(tests.every(test=>test[i%test.length]))
          throw Error('Surviving index '+[u,f,i]);
        counts.indexSieve++;
      }
    }
  }
  if(proofs.size!==records.length||proofs.size!==counts.singleModulus+counts.indexSieve)
    throw Error('Extraneous or duplicated certificate');
  function groupOrder(p) {
    let count=1;
    for(let x=0;x<p;x++) for(let y=0;y<p;y++)
      if((y*y-x*(x*x-4*x+8))%p===0) count++;
    return count;
  }
  if(groupOrder(3)!==2||groupOrder(5)!==4) throw Error('Torsion reduction');
  for(let a=0;a<16;a++) for(let b=0;b<16;b++) if((a%2||b%2)){
    const quartic=2*a**4+8*a*a*b*b-8*b**4;
    for(let y=0;y<16;y++) if((quartic-y*y)%16===0) throw Error('Isogeny descent');
  }
  return counts;
}

const rows=JSON.parse(readFileSync(new URL('./small-first-unbounded.json',import.meta.url),'utf8'));
console.log(JSON.stringify(verifySmallFirst(10000,rows)));
