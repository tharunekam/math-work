function residueSearch(p,e,maxdegree,ratioList){
 const M=x=>(x%p+p)%p, A=(b,m)=>{if(!b)throw Error(m)}, iv=Array(p).fill(0);iv[1]=1;for(let i=2;i<p;i++)iv[i]=M(-Math.floor(p/i)*iv[p%i]);for(let i=1;i<p;i++)A(M(i*iv[i])===1,"prime");
 const grid=[];for(let i=0;i<=3;i++)for(let j=-3;j<=3;j++)if(i>0||j>0)grid.push([i,j]);grid.push([0,0]);
 const mon=[];for(let i=0;i<=2*e+3;i++)for(let j=0;j<=6;j++)if(i+j<=2*e+3&&(i+j)%2)mon.push([i,j]);
 const L=e+1,J=2*maxdegree+1;
 function kernel(rows,n){const a=rows.map(r=>r.map(M)),ps=[];let k=0;for(let c=0;c<n&&k<a.length;c++){let i=k;while(i<a.length&&!a[i][c])i++;if(i===a.length)continue;[a[k],a[i]]=[a[i],a[k]];let v=iv[a[k][c]];for(let j=c;j<n;j++)a[k][j]=M(a[k][j]*v);for(let i=0;i<a.length;i++)if(i!==k&&a[i][c]){let v=a[i][c];for(let j=c;j<n;j++)a[i][j]=M(a[i][j]-v*a[k][j]);}ps.push(c);k++;}return Array.from({length:n},(_,j)=>j).filter(j=>!ps.includes(j)).map(j=>{let v=Array(n).fill(0);v[j]=1;ps.forEach((c,i)=>v[c]=M(-a[i][j]));return v})}
 const dot=(a,b)=>M(a.reduce((s,v,i)=>s+v*b[i],0));
 const result=[];
 for(const ratio of ratioList){
 const [a,b=1]=ratio.split("/").map(Number),r=M(a*iv[b]);
 const zero=()=>Array(7).fill(0),add=(a,b)=>a.map((v,i)=>M(v+b[i])),scale=(a,b)=>a.map(v=>M(v*b));
 function apow(e){let q=Math.floor(e/7),v=1;for(let i=0;i<Math.abs(q);i++)v=M(v*(q<0?iv[r]:r));const z=zero();z[e-7*q]=v;return z;}
 function mul(a,b){let z=zero();for(let i=0;i<7;i++)for(let j=0;j<7;j++){let k=i+j;z[k%7]=M(z[k%7]+a[i]*b[j]*(k>=7?r:1));}return z}
 const blank=()=>Array.from({length:L},zero), one=()=>{let z=blank();z[0]=apow(0);return z};
 function sm(a,b){let z=blank();for(let i=0;i<L;i++)for(let j=0;j<L-i;j++)z[i+j]=add(z[i+j],mul(a[i],b[j]));return z}
 function powers(z){let a=[one()];for(let i=1;i<=7;i++)a.push(sm(a[i-1],z));return a}
 const t=blank();t[0]=apow(1);const co=[1,-14,49,-36];
 function residual(t,h){let z=powers(t),v=h<4?scale(apow(0),-r*co[h]):zero();for(let i=0;i<=3&&i<=h;i++)v=add(v,scale(z[7-2*i][h-i],co[i]));return v}
 for(let h=1;h<L;h++)t[h]=scale(mul(residual(t,h),apow(-6)),-iv[7]);
 for(let h=0;h<L;h++)A(residual(t,h).every(x=>!x),"infinity equation");
 const tp=powers(t),den=blank();for(let h=0;h<L;h++)for(let i=0;i<=3&&i<=h;i++)den[h]=add(den[h],scale(tp[6-2*i][h-i],(7-2*i)*co[i]));
 const inv=blank();inv[0]=scale(apow(-6),iv[7]);for(let h=1;h<L;h++){let z=zero();for(let i=1;i<=h;i++)z=add(z,mul(den[i],inv[h-i]));inv[h]=scale(mul(z,inv[0]),-1)}
 A(JSON.stringify(sm(den,inv))===JSON.stringify(one()),"infinity inverse");
 const rs=mon.map(([i,j])=>i+j<5?zero():sm(tp[j],inv)[(i+j-5)/2]);
 const K=kernel(Array.from({length:7},(_,q)=>rs.map(x=>x[q])),mon.length);
 A(K.length===mon.length-6,"residue rank");A(rs.every(v=>v[0]===0),"trace residue");
 function jc(x){let z=Array(J).fill(0);z[0]=M(x);return z}
 function pm(u,v){let z=jc(0);for(let i=0;i<J;i++)if(u[i])for(let j=0;i+j<J;j++)if(v[j])z[i+j]=M(z[i+j]+u[i]*v[j]);return z}
 function pp(u,k){let v=jc(1);for(let i=0;i<k;i++)v=pm(v,u);return v}
 function pi(u){A(u[0]!==0,"local unit");let v=jc(iv[u[0]]);for(let n=1;n<J;n++){let s=0;for(let i=1;i<=n;i++)s=M(s+u[i]*v[n-i]);v[n]=M(-s*v[0])}return v}
 function fpoly(u){let z=jc(0);for(let i=0;i<4;i++){let v=pp(u,7-2*i);for(let h=0;h<J;h++)z[h]=M(z[h]+co[i]*v[h])}return z}
 function deriv(u){let z=jc(0);for(let i=0;i<4;i++){let v=pp(u,6-2*i);for(let h=0;h<J;h++)z[h]=M(z[h]+(7-2*i)*co[i]*v[h])}return z}
 const columns=[],jets=[];
 for(let q=0;q<25;q++){
  const [i,j]=grid[q],x=jc(i),y=jc(j);x[1]=1;const target=fpoly(x).map(z=>M(r*z)),di=iv[deriv(y)[0]];
  A(di!==0,"smooth grid");for(let h=1;h<J;h++)y[h]=M((target[h]-fpoly(y)[h])*di);
  A(JSON.stringify(fpoly(y))===JSON.stringify(target),"local curve");jets.push(y);
  const yd=pi(deriv(y));A(JSON.stringify(pm(yd,deriv(y)))===JSON.stringify(jc(1)),"local inverse");
  const vv=mon.map(([i,j])=>pm(pm(pp(x,i),pp(y,j)),yd));
  columns.push(Array.from({length:maxdegree},(_,k)=>{const index=q===24?2*(k+1)-1:k;return K.map(v=>dot(v,vv.map(w=>M((q===24?1:2)*w[index]))))}));
 }
 function check(parts){let v=Array(K.length).fill(0);for(let [q,k,c] of parts)for(let h=0;h<v.length;h++)v[h]=M(v[h]+c*columns[q][k-1][h]);A(v.every(x=>!x),"residue control")}
 if(2*e<=maxdegree){
 check(grid.flatMap(([i,j],q)=>i===0?[[q,q===24?e:2*e,1]]:[]));
 let parts=[];for(let q=0;q<25;q++)if(grid[q][1]===0){let unit=[...jets[q].slice(1),0];let v=pp(pi(unit),2*e);if(q===24){for(let k=1;k<=e;k++)parts.push([q,k,v[2*e-2*k]])}else for(let k=1;k<=2*e;k++)parts.push([q,k,v[2*e-k]])}check(parts);
 }
 if(e===2){check(grid.flatMap(([i,j],q)=>i===2&&Math.abs(j)!==2?[[q,1,M((j*j-4)*iv[4])]]:[]));}

 const n=K.length;
 A(e===4&&n===27&&maxdegree===9,"sparse case");
 const U=Array.from({length:n},(_,i)=>[...columns.map(c=>c[0][i]),...Array.from({length:n},(_,j)=>+(i===j))]);
 for(let k=0;k<25;k++){let j=k;while(j<n&&!U[j][k])j++;A(j<n,"simple columns independent");[U[k],U[j]]=[U[j],U[k]];let a=iv[U[k][k]];for(let i=k;i<25+n;i++)U[k][i]=M(U[k][i]*a);for(let j=0;j<n;j++)if(j!==k&&U[j][k]){let a=U[j][k];for(let i=k;i<25+n;i++)U[j][i]=M(U[j][i]-a*U[k][i]);}}
 const T=U.map(u=>u.slice(25)),C=columns.map(c=>c.map(v=>T.map(u=>dot(u,v))));
 for(let q=0;q<25;q++)A(C[q][0].every((v,i)=>v===+(i===q)),"simple identity");
 A(kernel(T,n).length===0,"transformation invertible");
 const counts=Array(8).fill(0),methods={cokernel:0,disjointBases:0,exactHyperplanes:0},failures=[],extra=[],forced=new Set();
 function direct(support,ex){let cc=[...support.map(q=>columns[q][0]),...ex.map(([q,k])=>columns[q][k])];return kernel(Array.from({length:n},(_,i)=>cc.map(c=>c[i])),cc.length).length}
 function greedy(rows,d){const used=new Set(),B=[];for(let i=0;i<rows.length;i++){let v=rows[i].slice();for(let [j,w] of B){let a=v[j];if(a)for(let k=j;k<d;k++)v[k]=M(v[k]-a*w[k]);}let j=v.findIndex(x=>x);if(j<0)continue;let a=iv[v[j]];for(let k=j;k<d;k++)v[k]=M(v[k]*a);B.push([j,v]);used.add(i);if(B.length===d)break;}return used}
 let checks=0,controls=0,directFailures=0;
 function checkExcess(){
   let a=extra.length,s=forced.size,b=maxdegree-a-s;counts[a]++;checks++;
   let J=kernel([extra.map(([q,k])=>C[q][k][25]),extra.map(([q,k])=>C[q][k][26])],a),d=J.length;
   const available=Array.from({length:25},(_,q)=>q).filter(q=>!forced.has(q));
   let directBad=false;
   if(checks%997===0){const support=[...forced,...available.slice(0,b)];directBad=direct(support,extra)>0;controls++;if(directBad)directFailures++}
   if(!d){A(!directBad,"direct mismatch");methods.cokernel++;return}
   const R=available.map(i=>J.map(v=>dot(v,extra.map(([q,k])=>C[q][k][i]))));
   let rows=R.slice(),good=true;
   for(let j=0;j<=b;j++){const B=greedy(rows,d);if(B.size!==d){good=false;break}rows=rows.filter((_,i)=>!B.has(i));}
   if(good){A(!directBad,"direct mismatch");methods.disjointBases++;return}
   methods.exactHyperplanes++;
   let bad=null;
   const fullK=kernel(R,d);
   if(fullK.length)bad=fullK[0];
   else {
     function comb(from,selected){if(bad)return;if(selected.length===d-1){let V=kernel(selected.map(i=>R[i]),d);if(V.length===1&&R.filter(row=>dot(row,V[0])!==0).length<=b)bad=V[0];return;}for(let i=from;i<=R.length-(d-1-selected.length);i++)comb(i+1,[...selected,i]);}
     comb(0,[]);
   }
   A(!directBad||bad,"direct mismatch");
   if(bad){const support=[...forced,...available.filter((_,i)=>dot(R[i],bad)!==0)];A(support.length+a<=maxdegree&&direct(support,extra)>0,"dependent witness");failures.push({extra:extra.map(x=>x.slice()),support});}
 }
 function dfs(from,lastCount){if(extra.length===7)return;for(let q=from;q<25;q++){let fresh=!forced.has(q),k=extra.length&&q===from?lastCount+1:1;if(extra.length+1+forced.size+(fresh?1:0)>maxdegree)continue;
   if(fresh)forced.add(q);extra.push([q,k]);checkExcess();dfs(q,k);extra.pop();if(fresh)forced.delete(q);
 }}
 dfs(0,0);
 result.push({ratio,dimension:n,counts,methods,checks,controls,directFailures,failures});

 }
 return {p,e,maxdegree,grid,mon,result};
}
const ratios=["6/5","5/4","4/3","3/2","5/3","2","12/5","5/2","3","10/3","15/4","4","5","6","20/3","15/2","10","12","15","20","30","60"];
const [p,e,d,start='0',end='22']=process.argv.slice(2);
console.log(JSON.stringify(residueSearch(+p,+e,+d,ratios.slice(+start,+end)),null,2));
