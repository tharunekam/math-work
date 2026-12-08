'use strict';
// Detect the algebraically independent observer stratum by a necessary split-prime
// specialization, then distinguish every surviving coordinate formula exactly in Q(zeta_5).
function pentagonGeneric(){
 const p=65521,red=x=>(x%p+p)%p,sm=(a,b)=>mod(a*b),mod=red;
 function pow(a,n){let v=1;while(n){if(n&1)v=sm(v,a);a=sm(a,a);n=Math.floor(n/2);}return v;}
 function prime(n){for(let i=2;i*i<=n;i++)if(n%i===0)return false;return n>1;}
 if(!prime(p))throw Error('nonprime');let zeta=2;while(pow(zeta,5)!==1||zeta===1)zeta++;
 const cycl=[1n,1n,1n,1n,1n],Z=()=>[0n,0n,0n,0n],one=[1n,0n,0n,0n];
 const add=(a,b)=>a.map((x,i)=>x+b[i]),sub=(a,b)=>a.map((x,i)=>x-b[i]),mul=(a,b)=>{const v=Array(7).fill(0n);for(let i=0;i<4;i++)for(let j=0;j<4;j++)v[i+j]+=a[i]*b[j];for(let i=6;i>=4;i--)for(let j=0;j<4;j++)v[i-4+j]-=v[i]*cycl[j];return v.slice(0,4);};
 const cyc=[one,[0n,1n,0n,0n]];for(let k=2;k<5;k++)cyc.push(mul(cyc.at(-1),cyc[1]));const at=k=>cyc[(k%5+5)%5];
 function conj(a,i){return a.reduce((s,c,j)=>add(s,at(i*j).map(x=>x*c)),Z());}
 const canonical=(v,d)=>{const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;let g=v.reduce(gcd,d);if(d<0n)g=-g;return v.map(c=>c/g).join(',')+'/'+(d/g);};
 function exact(t){const [i,j,k,l,m,n]=t,A=sub(at(-j),at(-i)),B=sub(at(j),at(i)),C=sub(at(-k),at(-i)),D=sub(at(k),at(i)),det=sub(mul(A,D),mul(B,C)),denIn=mul(mul(conj(det,2),conj(det,3)),conj(det,4)),norm=mul(det,denIn);if(!norm[0]||norm.slice(1).some(Boolean))throw Error('cyclotomic norm');
  const h=[1,2].map(j=>sub(sub(one.map(x=>2n*x),at(j)),at(-j)));
  const old=h.map(q=>[q,Z(),Z(),Z()]);for(let j=0;j<5;j++)old.push([one,at(-j).map(x=>-x),at(j).map(x=>-x),one]);
  const result=[];for(let a=0;a<4;a++){const l1=sub(old[l][a],old[m][a]),l2=sub(old[l][a],old[n][a]);for(const v of [sub(mul(l1,D),mul(B,l2)),sub(mul(A,l2),mul(l1,C))])result.push(canonical(mul(v,denIn),norm[0]));}
  return result.join(';');
 }
 const units=Array.from({length:5},(_,i)=>pow(zeta,i)),atp=k=>units[(k%5+5)%5],dist=(x,y,q,r)=>sm(mod(x-q),mod(y-r)),probes=[[19,83],[137,211],[307,431]],survivors=[];
 const prepared=probes.map(([x,y])=>{const K=[1,2].map(i=>mod(2-atp(i)-atp(-i)));for(let i=0;i<5;i++)K.push(dist(x,y,atp(i),atp(-i)));if(new Set(K).size!==7||K.includes(0))throw Error('degenerate specialization');return {x,y,K};});
 function passes(t,probe){const [i,j,k,l,m,n]=t,{x,y,K}=probe,A=mod(atp(-j)-atp(-i)),B=mod(atp(j)-atp(i)),C=mod(atp(-k)-atp(-i)),D=mod(atp(k)-atp(i)),det=mod(A*D-B*C);if(!det)throw Error('singular reduced triple');
  const d=pow(det,p-2),L=mod(K[l]-K[m]),T=mod(K[l]-K[n]),X=sm(d,mod(L*D-B*T)),Y=sm(d,mod(A*T-L*C));if(dist(X,Y,atp(i),atp(-i))!==K[l])return false;
  const fresh=new Set();for(let j=0;j<5;j++){const h=dist(X,Y,atp(j),atp(-j));if(!K.includes(h))fresh.add(h);}const toSeed=dist(X,Y,x,y);if(toSeed&&!K.includes(toSeed))fresh.add(toSeed);return fresh.size<=1;
 }
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(let k=j+1;k<5;k++)for(let l=0;l<7;l++)for(let m=0;m<7;m++)for(let n=0;n<7;n++){const t=[i,j,k,l,m,n];if(prepared.every(q=>passes(t,q)))survivors.push(t);}
 const formulas=new Set(survivors.map(exact));return {prime:p,zeta,probes,descriptions:3430,survivingDescriptions:survivors.length,distinctFormulaUpper:formulas.size,formulas:[...formulas].sort(),survivors};
}
module.exports={pentagonGeneric};
if(require.main===module)console.log(JSON.stringify(pentagonGeneric(),null,2));
