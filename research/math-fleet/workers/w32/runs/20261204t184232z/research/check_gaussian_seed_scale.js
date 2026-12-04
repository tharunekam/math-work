"use strict";
const seedA=[[-5,-3],[-5,-1],[-4,-4],[-4,-2],[-4,0],[-3,-3],[-3,-1],[-3,1],[-2,-4],[-2,-2],[-2,0],[-1,-3],[-1,-1],[-1,1],[0,-2],[0,0]];
const seedB=[[-5,-2],[-5,0],[-4,-3],[-4,-1],[-4,1],[-3,-4],[-3,-2],[-3,0],[-2,-3],[-2,-1],[-2,1],[-1,-4],[-1,-2],[-1,0],[0,-3],[0,-1]];
const key=z => z.join(",");
const norm=z => z[0]*z[0]+z[1]*z[1];
const add=(z,w) => [z[0]+w[0],z[1]+w[1]];
const sub=(z,w) => [z[0]-w[0],z[1]-w[1]];
const mul=(z,w) => [z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]];
function convolution(X,Y,operation){
  const outputs=new Map();
  for(const x of X)for(const y of Y){
    const z=operation(x,y);
    if(!z.every(Number.isSafeInteger))throw Error("Unsafe Gaussian integer");
    outputs.set(key(z),z);
  }
  return [...outputs.values()];
}
function statistics(A,B,D){
  const bset=new Set(B.map(key));
  const norms=new Set(D.map(norm));
  return {cardA:A.length,cardB:B.length,overlap:A.filter(z=>bset.has(key(z))).length,
          distinctDifferenceVectors:D.length,distinctSquaredDistances:norms.size,
          maxValue:Math.max(...norms),zeroInPalette:norms.has(0)};
}
function mod(x,p){return (x%p+p)%p;}
function inverse(x,p){
  for(let s=1;s<p;s++)if(mod(s*x,p)===1)return s;
  throw Error("No modular inverse");
}
function residue(z,pi){
  const p=norm(pi),imageI=mod(-pi[0]*inverse(pi[1],p),p);
  return mod(z[0]+imageI*z[1],p);
}
function reduceGaussian(z,M){
  const n=norm(M);
  const quotient=[Math.round((z[0]*M[0]+z[1]*M[1])/n),
                  Math.round((z[1]*M[0]-z[0]*M[1])/n)];
  return sub(z,mul(quotient,M));
}
function run(){
  const differences=convolution(seedA,seedB,sub);
  const counts=new Map();
  for(const a of seedA)for(const b of seedB){
    const d=key(sub(a,b));counts.set(d,(counts.get(d)||0)+1);
  }
  let energy=0;
  const histogram={};
  for(const c of counts.values()){energy+=c*c;histogram[c]=(histogram[c]||0)+1;}
  const disk=[];
  for(let x=-6;x<=6;x++)for(let y=-6;y<=6;y++){
    if(mod(x+y,2)===1&&norm([x,y])<=29)disk.push([x,y]);
  }
  if(disk.length!==52||!disk.every(z=>counts.has(key(z))))throw Error("Incomplete seed disk");
  const setB=new Set(seedB.map(key));
  if(!seedA.every(z=>setB.has(key(add(mul([0,1],z),[-4,1])))))throw Error("Rotation mismatch");
  const beta=[3,2],radix=[];
  if(new Set(seedA.map(z=>residue(z,beta))).size!==13)throw Error("Missing base residue");
  let A=seedA,B=seedB,D=differences;
  for(let r=1;r<=3;r++){
    const direct=convolution(A,B,sub),dict=new Set(D.map(key));
    if(direct.length!==D.length||!direct.every(z=>dict.has(key(z))))throw Error("Cross-term mismatch");
    radix.push({r,...statistics(A,B,D)});
    if(r!==3){
      A=convolution(seedA,A,(d,x)=>add(d,mul(beta,x)));
      B=convolution(seedB,B,(d,x)=>add(d,mul(beta,x)));
      D=convolution(differences,D,(d,x)=>add(d,mul(beta,x)));
    }
  }
  const pi1=[11,4],pi2=[10,7],M=mul(pi1,pi2);
  const e1=mul(pi2,[inverse(residue(pi2,pi1),norm(pi1)),0]);
  const e2=mul(pi1,[inverse(residue(pi1,pi2),norm(pi2)),0]);
  const lift=(x,y)=>reduceGaussian(add(mul(e1,x),mul(e2,y)),M);
  const CA=convolution(seedA,seedA,lift),CB=convolution(seedB,seedB,lift);
  const actual=convolution(CA,CB,sub);
  const residueDifferenceSet=new Set(actual.map(z=>[residue(z,pi1),residue(z,pi2)].join(",")));
  if(CA.length!==256||CB.length!==256||residueDifferenceSet.size!==52*52)
    throw Error("CRT count mismatch");
  return {seedNormBound:29,seedA,seedB,differenceMultiplicityHistogram:histogram,additiveEnergy:energy,
          radixBase:beta,radix,
          CRT:{primes:[norm(pi1),norm(pi2)],generators:[pi1,pi2],modulus:M,
               distinctResidueDifferenceWords:residueDifferenceSet.size,...statistics(CA,CB,actual)}};
}
if(typeof module!=="undefined"&&typeof require!=="undefined"&&require.main===module)
 process.stdout.write(JSON.stringify(run(),null,2)+"\n");
