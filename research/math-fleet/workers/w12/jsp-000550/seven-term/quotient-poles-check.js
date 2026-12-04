function replay(p){
 const ratios="6/5 5/4 4/3 3/2 5/3 2 12/5 5/2 3 10/3 15/4 4 5 6 20/3 15/2 10 12 15 20 30 60".split(" ");
 const M=x=>(x%p+p)%p,assert=(b,m)=>{if(!b)throw Error(m)};
 const iv=Array(p).fill(0);iv[1]=1;for(let i=2;i<p;i++)iv[i]=M(-Math.floor(p/i)*iv[p%i]);
 for(let i=1;i<p;i++)assert(M(i*iv[i])===1,"prime");
 const mon=[],grid=[];for(let i=0;i<7;i++)for(let j=0;j<7;j++)if(i+j<=7&&(i+j)%2)mon.push([i,j]);
 for(let i=0;i<=3;i++)for(let j=-3;j<=3;j++)if(i>0||j>0)grid.push([i,j]);grid.push([0,0]);
 const N=mon.length+1,zero=()=>Array(7).fill(0),add=(a,b)=>a.map((v,i)=>M(v+b[i])),scale=(a,b)=>a.map(v=>M(v*b));
 function kernel(rows,n){const a=rows.map(r=>r.map(M)),ps=[];let k=0;for(let c=0;c<n&&k<a.length;c++){let i=k;while(i<a.length&&!a[i][c])i++;if(i===a.length)continue;[a[k],a[i]]=[a[i],a[k]];let v=iv[a[k][c]];for(let j=c;j<n;j++)a[k][j]=M(a[k][j]*v);for(let i=0;i<a.length;i++)if(i!==k&&a[i][c]){let v=a[i][c];for(let j=c;j<n;j++)a[i][j]=M(a[i][j]-v*a[k][j]);}ps.push(c);k++;}return Array.from({length:n},(_,j)=>j).filter(j=>!ps.includes(j)).map(j=>{let v=Array(n).fill(0);v[j]=1;ps.forEach((c,i)=>v[c]=M(-a[i][j]));return v})}
 function rank(rows,n){return n-kernel(rows,n).length}
 const dot=(a,b)=>M(a.reduce((s,v,i)=>s+v*b[i],0));
 function* choose(n,k,i=0,a=[]){if(!k){yield a;return;}for(let j=i;j<=n-k;j++)yield* choose(n,k-1,j+1,[...a,j]);}
 const out=[],L=13,axes=grid.map(([i,j],q)=>q<24&&(!i||!j)?q:-1).filter(q=>q>=0);
 assert(N===19&&axes.length===6,"dimensions");
 for(const ratio of ratios){
 const [a,b=1]=ratio.split("/").map(Number),r=M(a*iv[b]);function powA(e){const q=Math.floor(e/7);let v=1;for(let i=0;i<Math.abs(q);i++)v=M(v*(q<0?iv[r]:r));const z=zero();z[e-7*q]=v;return z;}
 function mul(a,b){let z=zero();for(let i=0;i<7;i++)for(let j=0;j<7;j++){let k=i+j;z[k%7]=M(z[k%7]+a[i]*b[j]*(k>=7?r:1));}return z;}
 function blank(){return Array.from({length:L},zero)}
 function sm(a,b){let z=blank();for(let i=0;i<L;i++)for(let j=0;j<L-i;j++)z[i+j]=add(z[i+j],mul(a[i],b[j]));return z;}
 function shift(a,i){return Array.from({length:L},(_,j)=>j<i?zero():a[j-i])}
 function ss(a,b){return a.map(v=>scale(v,b))}
 function sa(a,b){return a.map((v,i)=>add(v,b[i]))}
 const one=()=>{let a=blank();a[0]=powA(0);return a};
 function powers(z){let zs=[one()];for(let j=1;j<=7;j++)zs.push(sm(zs[j-1],z));return zs}
 const z=blank(), co=[1,-14,49,-36];z[0]=powA(1);
 function residual(z,h){const Z=powers(z);let v=h%2===0&&h/2<4?scale(powA(0),-r*co[h/2]):zero();for(let i=0;i<=3&&2*i<=h;i++)v=add(v,scale(Z[7-2*i][h-2*i],co[i]));return v}
 for(let h=2;h<L;h+=2)z[h]=scale(mul(residual(z,h),powA(-6)),-iv[7]);
 for(let h=0;h<L;h++)assert(residual(z,h).every(x=>!x),"series");
 function invs(a,a0inv){let u=blank();u[0]=a0inv;for(let h=1;h<L;h++){let v=zero();for(let i=1;i<=h;i++)v=add(v,mul(a[i],u[h-i]));u[h]=scale(mul(v,a0inv),-1);}const ch=sm(a,u);assert(JSON.stringify(ch)===JSON.stringify(one()),"inverse");return u;}
 const Z=powers(z),F=blank();co.forEach((c,i)=>F[2*i]=scale(powA(0),c));const iF=invs(F,powA(0));
 const cols=mon.map(([i,j])=>shift(sm(Z[j],iF),7-i-j));
 function X(i){let v=blank();v[0]=powA(0);v[1]=scale(powA(0),-i);return shift(invs(v,powA(0)),1)}
 function Y(j){let v=z.map(u=>u.slice());v[1]=add(v[1],scale(powA(0),-j));return shift(invs(v,powA(-1)),1)}
 const f0=sm(X(0),Y(0));cols.push(f0);
 function vector(v){for(let i=1;i<L;i+=2)assert(v[i].every(x=>!x),"parity");return v.filter((_,i)=>i>0&&i%2===0).flat()}
 const base=cols.map(vector);
 const ev=grid.map(([x,y])=>!x&&!y?[...Array(N-1).fill(0),1]:[...mon.map(([i,j])=>M(x**i*y**j)),x===0?M(-36*iv[M(y)]):y===0?M(-36*iv[r]*iv[M(x)]):0]);
 function rows(C,e){return Array.from({length:7*(e-1)},(_,i)=>C.map(c=>c[i]))}
 const simple=[];
 for(const e of [2,3,4]){
 const K=kernel(rows(base,e),N),d=K.length;
 if(e===4){assert(d===0,"simple high contact");simple.push({e,d});continue}
 assert(d===(e===2?12:5),"simple contact dimensions");
 const E=ev.map(row=>K.map(v=>dot(row,v)));assert(kernel(E,d).length===0,"evaluation injective");
 let min=25,checked=0,supports=[];
 if(e===2){const H=kernel(Array.from({length:d},(_,j)=>E.map(row=>row[j])),25);
 for(const ix of choose(25,5)){checked++;const mat=H.map(row=>ix.map(i=>row[i]));let n=kernel(mat,5).length;if(n){supports.push({ix,n});}}
 assert(JSON.stringify(supports)===JSON.stringify([{ix:[1,4,8,18,22],n:1},{ix:[5,7,17,23,24],n:1},{ix:[10,12,13,14,16],n:1}]),"simple equality supports");
 }else{for(const ix of choose(25,d-1)){const V=kernel(ix.map(i=>E[i]),d);if(V.length!==1)continue;checked++;const support=E.map((row,i)=>dot(row,V[0])?i:-1).filter(i=>i>=0);min=Math.min(min,support.length);}assert(min>=8,"simple h6");}
 simple.push({e,d,checked,min:e===2?null:min,supports});
 }
 const dbl=grid.slice(0,24).map(([i,j])=>sa(sm(X(i),Y(j)),sm(X(-i),Y(-j))));
 const tri=grid.slice(0,24).map(([i,j])=>sa(sm(sm(X(i),X(i)),Y(j)),ss(sm(sm(X(-i),X(-i)),Y(-j)),-1)));
 function deriv(i){let v=1;for(let j=-3;j<=3;j++)if(i!==j)v=M(v*(i-j));return v}
 function slope(i,j){return M(r*deriv(i)*iv[deriv(j)])}
 let D0=sm(f0,f0);
 for(const q of axes){let [i,j]=grid[q],l=slope(i,j);let c=i===0?M(l*iv[M(j*j)]):iv[M(i*i*l)];D0=sa(D0,ss(dbl[q],-c))}
 dbl.push(D0);
 const D=dbl.map(vector),T=tri.map(vector);
 const repeated={};
 function test(name,sets,e){let failures=[],min=999;for(const [i,extra] of sets.entries()){const C=[...base,...extra],nullity=C.length-rank(rows(C,e),C.length);min=Math.min(min,C.length-nullity);if(nullity)failures.push({i,nullity});}repeated[name]={tested:sets.length,failures,minRank:min};}
 test("e4_one_double",D.map(d=>[d]),4);
 test("e6_one_double",D.map(d=>[d]),6);
 test("e7_two_doubles",[...choose(25,2)].map(ix=>ix.map(i=>D[i])),7);
 // The non-origin triple basis has at most double poles at other points in its x row.
 // Overapproximate by including every possible double at those points, not merely exact corrections.
 test("e7_nonorigin_triple",grid.slice(0,24).map(([i,j],q)=>[T[q],...D.filter((_,k)=>k<24&&k!==q&&grid[k][0]===i)]),7);
 // At origin, f0^3 has possible triple/double poles only on axes.
 // The raw triples with i=0 have extra double poles on the x=0 row, still axes;
 // raw triples with j=0 have extra double poles on their x row, so add those corrections first.
 const TA=axes.map(q=>{const [i,j]=grid[q];let v=tri[q];for(let k=0;k<24;k++)if(k!==q){let [x,y]=grid[k],c=0;if(x===i&&y!==j)c+=iv[M(y-j)];if(x===-i&&y!==-j)c-=iv[M(y+j)];if(c)v=sa(v,ss(dbl[k],-M(c*slope(x,y))));}return vector(v)});
 test("e7_origin_triple",[[vector(sm(sm(f0,f0),f0)),...axes.map(q=>D[q]),...TA,D[24]]],7);


 // Full local Laurent triangular elimination for quotient pole orders up to seven,
 // including the fixed origin (use twice the quotient order upstairs).
 const J=15;
 function jconstant(x){let z=Array(J).fill(0);z[0]=M(x);return z}
 function pm(u,v){let z=Array(J).fill(0);for(let i=0;i<J;i++)if(u[i])for(let j=0;i+j<J;j++)if(v[j])z[i+j]=M(z[i+j]+u[i]*v[j]);return z}
 function pp(u,k){let v=jconstant(1);for(let i=0;i<k;i++)v=pm(v,u);return v}
 function pinv(u){assert(u[0]!==0,"local unit");let v=jconstant(iv[u[0]]);for(let n=1;n<J;n++){let s=0;for(let i=1;i<=n;i++)s=M(s+u[i]*v[n-i]);v[n]=M(-s*v[0]);}return v}
 function fpoly(u){let v=jconstant(1);for(let i=-3;i<=3;i++){let x=u.slice();x[0]=M(x[0]-i);v=pm(v,x)}return v}
 const jets=grid.map(([i,j])=>{let u=jconstant(i);u[1]=1;let v=jconstant(j),target=fpoly(u).map(x=>M(r*x));for(let n=1;n<J;n++)v[n]=M((target[n]-fpoly(v)[n])*iv[deriv(j)]);assert(JSON.stringify(fpoly(v))===JSON.stringify(target),"local curve");assert(v[1]===slope(i,j),"local tangent");return v;});
 const terms=new Map(),localcache=new Map(),vcache=new Map();
 function term(i,j,a,b){let key=[i,j,a,b].join(",");if(!terms.has(key))terms.set(key,[i,j,a,b]);return key}
 function expr(key,c=1){return new Map([[key,M(c)]])}
 function comb(u,v,c){let z=new Map(u);for(let [k,w] of v){let b=M((z.get(k)||0)+c*w);if(b)z.set(k,b);else z.delete(k)}return z}
 function local(key,q,k){let cachekey=key+"/"+q;if(!localcache.has(cachekey)){let [i,j,a,b]=terms.get(key),[x,y]=grid[q],v=jets[q].slice();v[0]=M(v[0]-j);let u=jconstant(x-i);u[1]=1;let d=0;if(!u[0]){d+=a;u=jconstant(1)}if(!v[0]){d+=b;v=[...v.slice(1),0]}let c=d>=2?pm(pp(pinv(u),a),pp(pinv(v),b)):jconstant(0);localcache.set(cachekey,{d,c})}
 let {d,c}=localcache.get(cachekey);return d>=k?c[d-k]:0;}
 function coeff(u,q,k){let v=0;for(let [key,c] of u)v=M(v+c*local(key,q,q===24?2*k:k));return v}
 function leadInv(q,k){if(q!==24)return slope(...grid[q]);let z=1;for(let i=0;i<k;i++)z=M(z*r);return z;}
 const B=Array.from({length:8},()=>[]);let localChecks=0;
 for(let d=2;d<=7;d++){
   for(let q=0;q<24;q++){
     let [i,j]=grid[q],u=comb(expr(term(i,j,d-1,1)),expr(term(-i,-j,d-1,1)),d%2?-1:1);
     for(let k=d-1;k>=2;k--)for(let v=0;v<25;v++)if(v!==q){let c=coeff(u,v,k);if(c)u=comb(u,B[k][v],-M(c*leadInv(v,k)))}
     for(let v=0;v<25;v++)for(let k=2;k<=d;k++){if(v===q&&k<d)continue;assert(coeff(u,v,k)===(v===q?iv[leadInv(q,d)]:0),"normalized pole");localChecks++}
     B[d][q]=u;
   }
   let u=expr(term(0,0,d,d));
   for(let k=d;k>=2;k--)for(let v=0;v<24;v++){let c=coeff(u,v,k);if(c)u=comb(u,B[k][v],-M(c*leadInv(v,k)))}
   for(let v=0;v<24;v++)for(let k=2;k<=d;k++){assert(coeff(u,v,k)===0,"origin isolation");localChecks++}
   assert(coeff(u,24,d)===iv[leadInv(24,d)],"origin leading");
   B[d][24]=u;
 }
 const XP=new Map(),YP=new Map();
 function xp(i,a){let k=i+"/"+a;if(!XP.has(k))XP.set(k,a===0?one():a===1?X(i):sm(xp(i,a-1),xp(i,1)));return XP.get(k)}
 function yp(j,b){let k=j+"/"+b;if(!YP.has(k))YP.set(k,b===0?one():b===1?Y(j):sm(yp(j,b-1),yp(j,1)));return YP.get(k)}
 function vinf(u){let z=blank();for(let [key,c] of u){if(!vcache.has(key)){let [i,j,a,b]=terms.get(key);vcache.set(key,sm(xp(i,a),yp(j,b)))}z=sa(z,ss(vcache.get(key),c))}return vector(z)}
 const BB=[null,null,...B.slice(2).map(x=>x.map(vinf))];
 for(let q=0;q<25;q++)assert(JSON.stringify(BB[2][q])===JSON.stringify(D[q]),"two double constructions");
 // Project to the cokernel of the normalized simple-pole contact matrix once.
 // All the remaining exhaustive tests then have only two or three columns.
 for(let e of [5,6]){
   const n=7*(e-1),left=kernel(base.map(c=>c.slice(0,n)),n);
   assert(left.length===n-19,"simple contact full rank");
   const P=BB.slice(2).map(x=>x.map(c=>left.map(row=>dot(row,c.slice(0,n)))));
   const tab={};
   function check(name,list){let fails=[];for(let [i,extra] of list.entries())if(rank(extra[0].map((_,j)=>extra.map(c=>c[j])),extra.length)!==extra.length)fails.push(i);tab[name]={tested:list.length,failures:fails};}
   if(e===5){
      check("two_doubles",[...choose(25,2)].map(ix=>ix.map(i=>P[0][i])));
      check("one_triple",P[1].map((v,i)=>[P[0][i],v]));
   }else{
      check("three_doubles",[...choose(25,3)].map(ix=>ix.map(i=>P[0][i])));
      check("triple_and_double",P[1].flatMap((v,i)=>P[0].map((w,j)=>i===j?null:[P[0][i],v,w]).filter(Boolean)));
      check("one_quadruple",P[2].map((v,i)=>[P[0][i],P[1][i],v]));
   }
   repeated["exact_e"+e]={localChecks,...tab};
 }


 // Search every excess-multiplicity multiset of size at most six for contact e=5.
 // Prefix dependence is sufficient to prune descendants. A second prime can
 // distinguish arithmetic rank loss from a genuine rational dependence.
 {
   const n=28,left=kernel(base.map(c=>c.slice(0,n)),n);
   assert(left.length===9,"contact rank");
   const P=BB.slice(2).map(x=>x.map(c=>left.map(row=>dot(row,c.slice(0,n)))));
   const failed=[],counts=Array(7).fill(0);
   function rec(prefix,echelon,from,lastCount){
     if(prefix.length===6)return;
     for(let q=from;q<25;q++){
       let cnt=prefix.length&&q===from?lastCount+1:1;
       let v=P[cnt-1][q].slice();
       for(let [pivot,w] of echelon){let a=v[pivot];if(a)for(let j=pivot;j<9;j++)v[j]=M(v[j]-a*w[j]);}
       let pivot=v.findIndex(x=>x!==0),next=[...prefix,q];counts[next.length]++;
       if(pivot===-1){failed.push(next);continue}
       let a=iv[v[pivot]];for(let j=pivot;j<9;j++)v[j]=M(v[j]*a);
       rec(next,[...echelon,[pivot,v]].sort((a,b)=>a[0]-b[0]),q,cnt);
     }
   }
   rec([],[],0,0);
   repeated.excess6_e5={counts,failed};
 }

 out.push({ratio,simple,repeated});
 }
 return {p,grid,mon,out};
}
console.log(JSON.stringify([replay(1009),replay(1013)],null,2));
