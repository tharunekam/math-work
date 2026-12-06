// Independent exact regression for nonmonic Schur specialization, including B=0,1.
'use strict';
const abs=x=>x<0n?-x:x;
const ev=(f,x)=>f.reduceRight((v,c)=>v*x+c,0n);
const fac=b=>{let m=1n;for(let i=2n;i<=b;i++)m*=i;return m;};
function check(x,msg){if(!x)throw Error(msg);}
function factor(v){v=abs(v);if(v===0n)throw Error('unexpected zero');for(let p=2n;p*p<=v;p++)if(v%p===0n)return p;return v;}
function main(){
 let cases=0,arithmetic=0,rootChecks=0,nonmonic=0,smallBound=0;
 for(let d=1;d<=3;d++)for(const lead of [-3,-2,2,3])for(let c0=-3;c0<=3;c0++)for(let c1=-2;c1<=2;c1++){
  const f=Array.from({length:d+1},(_,i)=>BigInt(i===d?lead:i===0?c0:i===1?c1:c0-c1));
  // Use a negative starting point, independent of the old positive scan.
  let a=-1n;while(ev(f,a)===0n)a--;
  const c=ev(f,a);
  for(const B of [0n,1n,2n,3n,4n]){
   const m=fac(B);
   let t=-1n,b=a+c*m*t,v=ev(f,b);
   while(v===0n||v===c||v===-c){t--;b=a+c*m*t;v=ev(f,b);}
   check(v%c===0n,'c divides value');const q=v/c;
   check((q-1n)%m===0n,'factorial congruence');arithmetic+=2;
   const p=factor(q);
   check(p>B,'prime exceeds cutoff');check(v%p===0n,'prime divides value');
   const z=(b%p+p)%p;check(ev(f,z)%p===0n,'root in prime field');
   rootChecks+=3;cases++;nonmonic++;if(B<=1n)smallBound++;
  }
 }
 return {cases,arithmetic,rootChecks,nonmonic,smallBound,failures:0};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(main()));
