'use strict';

function rk(A,p){let a=A.map(r=>r.map(c=>(c%p+p)%p)),m=a.length,n=a[0]?.length||0,r=0,ps=[];for(let j=0;j<n;j++){let i=r;while(i<m&&!a[i][j])i++;if(i===m)continue;[a[r],a[i]]=[a[i],a[r]];let inv=1;while(a[r][j]*inv%p!==1)inv++;a[r]=a[r].map(x=>x*inv%p);for(let l=0;l<m;l++)if(l!==r&&a[l][j]){let q=a[l][j];a[l]=a[l].map((x,t)=>(x-q*a[r][t]+p*p)%p);}ps.push(j);r++;}const K=[];for(let j=0;j<n;j++)if(!ps.includes(j)){let v=Array(n).fill(0);v[j]=1;ps.forEach((c,i)=>v[c]=(p-a[i][j])%p);K.push(v);}return {r,ps,K};}


function ramifiedQuadratic(records,isotropic=false){
 const V=Array.from({length:17},(_,i)=>i),sq=new Set([1,2,4,8,9,13,15,16]),A=V.map(i=>V.map(j=>Number(sq.has((j-i+17)%17))));
 const norm=(x,q)=>(x%q+q)%q,inv=(x,q)=>{for(let y=1;y<q;y++)if(norm(x*y,q)===1)return y;throw Error('singular pivot');};
 const inverse=(mat,q)=>{const n=mat.length,b=mat.map((r,i)=>r.map(x=>norm(x,q)).concat(mat.map((_,j)=>Number(i===j))));
  for(let j=0;j<n;j++){let i=j;while(i<n&&b[i][j]%3===0)i++;if(i===n)throw Error('singular pivot block');[b[i],b[j]]=[b[j],b[i]];
   const u=inv(b[j][j],q);b[j]=b[j].map(x=>norm(x*u,q));
   for(let v=0;v<n;v++)if(v!==j){let c=b[v][j];b[v]=b[v].map((x,k)=>norm(x-c*b[j][k],q));}
  }return b.map(r=>r.slice(n));};
 const r=[];for(const rec of records){const digits=[...rec.projectiveDigits].map(Number),F=V.filter(i=>digits[i]<3),T=V.filter(i=>digits[i]===3),P=rec.finiteUnitPivot,J=F.filter(i=>!P.includes(i)),ell=rec.leftAnnihilator;
  function schur(t,q){const order=T.concat(P);const X=V.map(i=>V.map(j=>digits[i]===3?(i===j?1:norm(t[i]*A[i][j],q)):(i===j?norm(digits[i]+t[i],q):A[i][j])));
   const B=inverse(order.map(i=>order.map(j=>X[i][j])),q);
   return J.flatMap((i,l)=>J.slice(l).map(j=>{let val=X[i][j];for(let a=0;a<order.length;a++)for(let b=0;b<order.length;b++)val-=X[i][order[a]]*B[a][b]*X[order[b]][j];return norm(val,q);}));
  }
  const zero=V.map(()=>0),base=schur(zero,27);
  const columns=V.map(i=>schur(V.map(j=>i===j?3:0),9).map((a,k)=>norm((a-base[k])/3,3)));
  const L=base.map((_,i)=>columns.map(row=>row[i])),ker=rk(L,3).K;
  if(ker.length!==3||!V.every(i=>norm(columns[i].reduce((a,v,k)=>a+v*ell[k],0),3)===0))throw Error('derivative');
  const funcs=[];for(let x=0;x<27;x++){const c=[x%3,Math.floor(x/3)%3,Math.floor(x/9)],w=V.map(i=>norm(c.reduce((a,k,j)=>a+k*ker[j][i],0),3));
   const pos=schur(w.map(x=>3*x),27),neg=schur(w.map(x=>-3*x),27);const coeff=pos.map((v,j)=>norm((norm(v+neg[j]-2*base[j],27)/9)*2,3));const form=norm(ell.reduce((a,e,j)=>a+e*coeff[j],0),3);
   funcs.push({c,w,form});}
  const constant=norm(ell.reduce((a,e,j)=>a+e*(base[j]/3),0),3);const good=[];
  for(const t of funcs){const grad=t.c.map((a,i)=>{const ext=norm(t.c[0]+(i===0),3)+3*norm(t.c[1]+(i===1),3)+9*norm(t.c[2]+(i===2),3),minus=norm(t.c[0]-(i===0),3)+3*norm(t.c[1]-(i===1),3)+9*norm(t.c[2]-(i===2),3);return norm(2*(funcs[ext].form-funcs[minus].form),3);});
   if((isotropic?t.form===0:t.form!==0)&&grad.some(x=>x)&&T.every(i=>t.w[i]!==0)){for(const unit of (isotropic?[0]:[1,2]))if(isotropic||norm(constant+unit*t.form,3)===0)good.push({c:t.c,tangent:t.w,form:t.form,gradient:grad,ramificationUnit:unit});}
  }
  r.push({digits:rec.projectiveDigits,constant,formValues:funcs.reduce((a,x)=>(a[x.form]++,a),[0,0,0]),allInfinityNonzero:good.length,example:good[0]??null,units:[...new Set(good.map(x=>x.ramificationUnit))]});
 }return r;
}

function checkLift(chart, witness, e, unit, steps) {
 const p=3, V=Array.from({length:17},(_,i)=>i), sq=new Set([1,2,4,8,9,13,15,16]);
 const digits=[...chart.projectiveDigits].map(Number),T=V.filter(i=>digits[i]===3),F=V.filter(i=>digits[i]!==3);
 const P=chart.finiteUnitPivot,J=F.filter(i=>!P.includes(i)),order=T.concat(P,J),dim=P.length+T.length,d=17-dim;
 const A=V.map(i=>V.map(j=>Number(sq.has((j-i+17)%17))));
 const ell=chart.leftAnnihilator, horizon=steps+6, height=Math.ceil(horizon/e)+1;
 const modulus=3n**BigInt(height),piPower=3n*BigInt(unit),norm=z=>(z%modulus+modulus)%modulus;
 const R=n=>Array.from({length:n},(_,i)=>i),zero=()=>Array(e).fill(0n),scalar=n=>[norm(BigInt(n)),...Array(e-1).fill(0n)];
 const pi=zero();pi[1]=1n;
 function add(x,y){return x.map((a,i)=>norm(a+y[i]));} function neg(x){return x.map(a=>norm(-a));}
 function mul(x,y){const z=zero();for(let i=0;i<e;i++)for(let j=0;j<e;j++)z[(i+j)%e]+=x[i]*y[j]*(i+j>=e?piPower:1n);return z.map(norm);}
 function inv(x){const c=Number(x[0]%3n);if(!c)throw Error('nonunit');let z=scalar(c);for(let i=1;i<e*height;i*=2)z=mul(z,add(scalar(2),neg(mul(x,z))));return z;}
 function piTo(j){const v=zero();v[j%e]=norm(piPower**BigInt(Math.floor(j/e)));return v;}
 function digit(x,j){const a=j%e,h=Math.floor(j/e),w=3n**BigInt(h);if(x[a]%w!==0n)throw Error('premature coefficient');return Number((x[a]/w)%3n)*((unit===2&&h%2)?2:1)%3;}
 function getS(y){const z=V.map(i=>mul(pi,y[i]));
  const X=order.map(i=>order.map(j=>digits[i]===3?(i===j?scalar(1):(A[i][j]?z[i]:zero())):(i===j?add(scalar(digits[i]),z[i]):scalar(A[i][j]))));
  for(let k=0;k<dim;k++){let i=k;while(i<dim&&X[i][k][0]%3n===0n)i++;if(i===dim)throw Error('singular Schur pivot');[X[i],X[k]]=[X[k],X[i]];
   const iv=inv(X[k][k]);for(let j=k+1;j<17;j++)X[k][j]=mul(iv,X[k][j]);
   for(let i=k+1;i<17;i++){const c=neg(X[i][k]);for(let j=k+1;j<17;j++)X[i][j]=add(X[i][j],mul(c,X[k][j]));}
  }
  const S=[];for(let i=dim;i<17;i++)for(let j=i;j<17;j++){const z=X[i][j];if(z.some((v,k)=>v!==X[j][i][k]))throw Error('nonsymmetric Schur complement');S.push(z);}return S;
 }
 function equations(y){const S=getS(y),last=S.reduce((v,s,i)=>add(v,mul(s,scalar(ell[i]))),zero());return {S,last};}
 const t=witness.tangent.map(scalar);
 const lead=equations(t);if(d!==5||digit(lead.last,0)||digit(lead.last,1)||digit(lead.last,2))throw Error('not a zero on quadratic chart');
 const columns=V.map(k=>{const y=t.map((x,i)=>i===k?add(x,pi):x);const z=equations(y);
  return z.S.map((s,i)=>digit(add(s,neg(lead.S[i])),2)).concat(digit(add(z.last,neg(lead.last)),3));});
 const allRows=R(16).map(i=>columns.map(c=>c[i]));
 const ri=rk(R(17).map(k=>R(15).map(i=>allRows[i][k])),3).ps;
 if(ri.length!==14)throw Error('linear Schur rank');
 const eqIds=ri.concat(15),M=eqIds.map(i=>allRows[i]),piv=rk(M,3).ps;
 if(piv.length!==15)throw Error('singular blown-up root');
 const jac=M.map(row=>piv.map(k=>row[k])),y=t.map(x=>x.slice()),corrections=[];
 function correction(rhs){const a=jac.map((r,i)=>r.concat(rhs[i]));for(let j=0;j<15;j++){let k=j;while(!a[k][j])k++;[a[j],a[k]]=[a[k],a[j]];
  const v=a[j][j];a[j]=a[j].map(z=>z*v%3);for(let i=0;i<15;i++)if(i!==j){const h=a[i][j];a[i]=a[i].map((z,k)=>(z+3-h*a[j][k]%3)%3);}
 }return a.map(r=>r[15]);}
 for(let j=1;j<=steps;j++){const {S,last}=equations(y);
  for(const i of ri)for(let s=0;s<j+1;s++)if(digit(S[i],s))throw Error('nonzero previous Schur digit');
  for(let s=0;s<j+2;s++)if(digit(last,s))throw Error('nonzero previous hypersurface digit');
  const err=ri.map(i=>digit(S[i],j+1)).concat(digit(last,j+2));const c=correction(err.map(z=>(3-z)%3));
  if(!jac.every((row,i)=>(err[i]+row.reduce((z,v,k)=>z+v*c[k],0))%3===0))throw Error('bad linear correction');
  const scale=piTo(j);piv.forEach((k,i)=>y[k]=add(y[k],mul(scalar(c[i]),scale)));corrections.push(c.join(''));
 }
 const end=equations(y);for(const si of end.S){for(let j=0;j<steps+2;j++)if(digit(si,j))throw Error('failed final full Schur precision');}
 return {ramificationIndex:e,piPowerEquals:3*unit,digits:chart.projectiveDigits,smoothTangent:witness.tangent,independentSchurRows:ri,jacobianPivotColumns:piv,freeCoordinates:V.filter(i=>!piv.includes(i)),jacobian:jac,iterations:steps,verifiedSchurExponent:steps+2,corrections,
   finalParameters:y.map(z=>z.map(v=>v.toString())),quotientPrecision:height};
}
function check(charts) {
 const anisotropic=ramifiedQuadratic(charts),isotropic=ramifiedQuadratic(charts,true);
 const a=anisotropic[0].example,b=anisotropic[1].example,c=isotropic[0].example;
 if(a.ramificationUnit!==1||b.ramificationUnit!==2||!c)throw Error("missing smooth tangent");
 const lifts=[checkLift(charts[0],a,2,1,128),checkLift(charts[1],b,2,2,128),checkLift(charts[0],c,3,1,128)];
 return {graph:"Paley(17)",residueCharacteristic:3,anisotropic,isotropic,lifts};
}
if(typeof module!=="undefined"&&require.main===module){const fs=require("node:fs");
 const charts=JSON.parse(fs.readFileSync(require("node:path").join(__dirname,"charts.json"),"utf8"));
 console.log(JSON.stringify(check(charts),null,2));}
