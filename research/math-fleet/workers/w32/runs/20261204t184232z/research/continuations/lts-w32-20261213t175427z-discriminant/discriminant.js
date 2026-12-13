function trial(q,a,b) {
 const P=a*a+b*b,B=q-1,Umax=2*B*B;
 const mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u], norm=([x,y])=>x*x+y*y, conj=([x,y])=>[x,-y], key=z=>z.join(",");
 const S=[],buckets=new Map(),labels=new Map(),alpha=[a,b],beta=conj(alpha),alpha2=mul(alpha,alpha);
 for(let x=-B;x<=B;x++)for(let y=-B;y<=B;y++){let z=[x,y],N=norm(z);S.push(z);if(!buckets.has(N))buckets.set(N,[]);buckets.get(N).push(z)}
 let words=0;for(let d of S)for(let e of S){let E=norm(d)+norm(e);if(!(E%2))continue;let H=mul(d,conj(e)),L=P*E+2*mul(alpha2,H)[0];if(!Number.isSafeInteger(L)||L<=0)throw Error("norm");if(!labels.has(L))labels.set(L,new Map());labels.get(L).set(key([...H,E]),[...H,E]);words++}
 let r=Math.floor(Math.sqrt(16*B**4/P)),shifts=[];for(let x=-r;x<=r;x++)for(let y=-r;y<=r;y++)if(P*(x*x+y*y)<=16*B**4)shifts.push([x,y]);
 let env=0,square=0,normfit=0,actual=0,fs=null,fn=null;
 for(let L of [...labels.keys()].sort((x,y)=>x-y)){let real=labels.get(L),[X,Y,E0]=[...real.values()].sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2])[0],recovered=new Set();
 for(let t of shifts){let [x,y]=mul(beta,t),H=[X+x,Y+y],E=E0-2*mul(alpha,t)[0],M=norm(H);if(M>Umax**2||E<=0||E>2*Umax||!(E%2))continue;env++;
 let D=E*E-4*M;if(D<0)continue;let d=Math.floor(Math.sqrt(D));if(d*d!==D||(E+d)%2)continue;let U=(E+d)/2,V=(E-d)/2;if(V<0||U>Umax)continue;square++;let k=key([...H,E]);if(!real.has(k)&&fs===null)fs=[L,...H,E,U,V];if(!buckets.has(U)||!buckets.has(V))continue;normfit++;
 let ok=buckets.get(U).some(z=>{let [x,y]=mul(H,conj(z));return x%U===0&&y%U===0&&Math.max(Math.abs(x/U),Math.abs(y/U))<=B&&norm([x/U,-y/U])===V});if(ok)recovered.add(k);else if(fn===null)fn=[L,...H,E,U,V]
 }if(recovered.size!==real.size||[...recovered].some(k=>!real.has(k)))throw Error("recovery");actual+=real.size;
 }
 return {q,a,b,P,n:q**4/2,words,K:labels.size,congruence_envelope:env,discriminant_fit:square,individual_norm_fit:normfit,actual_HE:actual,first_square_false_positive:fs,first_normfit_false_positive:fn};
}
const cases=[[4,3,4],[4,4,7],[4,8,9],[6,5,6],[6,7,12],[6,16,19],[8,7,8],[8,11,20],[8,33,40],[10,9,10],[10,17,30],[10,55,68]];
console.log(JSON.stringify(cases.map(c=>trial(...c))));
