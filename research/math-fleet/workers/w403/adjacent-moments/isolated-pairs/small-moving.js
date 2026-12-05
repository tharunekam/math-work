function admissibleSlopes(r,d){
 const out=[];function chain(t,left,least,sum){
 if(!t){if(!left)out.push(chain.path.slice());return;}
 for(let a=least;a<=sum+1&&a*t<=left;a++){chain.path.push(a);chain(t-1,left-a,a,sum+a);chain.path.pop();}
 }chain.path=[];chain(r,d,1,0);return out;}
function modThree(alpha){const d=alpha.reduce((a,b)=>a+b,0),n=Array(d+1).fill(0);
 for(const a of alpha)n[a]++;const last=Math.max(...alpha);
 for(const w of [0,1,2]){
   let first=1,offset=0,fac=w;
   if(!w){first=n.findIndex((k,i)=>i>0&&k%3);if(first<0){if(n.every(k=>k!==1))return true;continue;}
     if(n[first]%3!==1)continue;offset=first;fac=2;}
   const F=Array(2*d+1).fill(0);if(!w)F[first]=1;
   for(let j=w?1:first+1;j<=last;j++){
     const degree=j+offset;let y=degree%2?0:n[degree/2]||0;
     for(let i=1;i<degree;i++)y-=F[i]*F[degree-i];
     F[j]=((y%3+3)%3)*fac%3;
   }
   if(F.slice(1,last+1).some((v,i)=>!n[i+1]&&v||n[i+1]===1&&!v))continue;
   let ok=true;for(let i=1;i<=2*last;i++){let z=w*F[i]-(i%2?0:n[i/2]||0);
     for(let h=1;h<i;h++)z+=F[h]*F[i-h];if(z%3){ok=false;break;}}
   if(ok)return true;
 }return false;}

function residueOK(alpha,offsets,p){
const r=alpha.length,d=alpha.reduce((a,b)=>a+b,0),E=Array.from({length:p},()=>Array(d+1).fill(0));E[0][0]=1;let sum=0,n=0;
for(let i=0;i<r;i++){const a=alpha[i],w=(2**offsets[i])%p;n++;sum+=a;
 for(let j=Math.min(p-1,n);j>=1;j--)for(let b=sum;b>=a;b--)E[j][b]=(E[j][b]+w*E[j-1][b-a])%p;}
const rows=[];for(let b=p-2;b<=d;b++)rows.push(Array.from({length:p-1},(_,i)=>E[i+1][b]));
let row=0;for(let c=0;c<p-2;c++){let j=row;while(j<rows.length&&!rows[j][c])j++;if(j>=rows.length)continue;
 [rows[j],rows[row]]=[rows[row],rows[j]];let u=1;while((u*rows[row][c])%p!==1)u++;
 for(let k=c;k<p-1;k++)rows[row][k]=rows[row][k]*u%p;
 for(let j=0;j<rows.length;j++){if(j===row)continue;const h=rows[j][c];if(!h)continue;
  for(let k=c;k<p-1;k++)rows[j][k]=(rows[j][k]-h*rows[row][k]+p*p)%p;}
 row++;}
return rows.every(a=>a.slice(0,-1).some(Boolean)||a.at(-1)===0);}
function liftResidue(alpha,period,ps){let tries=0,hit=null;const h=[];
function walk(i){if(hit)return;if(i===alpha.length){tries++;if(ps.every(p=>residueOK(alpha,h,p)))hit=h.slice();return;}
const lo=i&&alpha[i]===alpha[i-1]?h[i-1]:0;for(let k=lo;k<period&&!hit;k++){h.push(k);walk(i+1);h.pop();}}
walk(0);return {tries,hit};}
function vTwo(n){return 31-Math.clz32(n&-n);}
function homogeneousGaps(d){const shift=Array.from({length:d},(_,a)=>vTwo(a+3)-vTwo(a+1)),gaps=[];for(let j=1;j<d;j++){
 const f=(j+1)*(j+2)/2,flip=(f/2**vTwo(f))%4===3,delta=shift[j]-shift[j-1];
 gaps.push(flip?{g:delta>0?1:1-delta}:{min:Math.max(2,2-delta)});
}return {shift,gaps};}
function homo(d,period,ps){const {shift,gaps}=homogeneousGaps(d),u=[0];let checked=0;const survivors=[];
function walk(j){if(j===gaps.length){checked++;const v=u.map((x,i)=>x+shift[i]);for(const p of ps){const A=Array(d+1).fill(0),B=A.slice();A[0]=B[0]=1;let n=0;
  for(let i=0;i<d;i++){n++;const g=2**(u[i]%period)%p,h=2**(v[i]%period)%p;for(let k=n;k>0;k--){A[k]=(A[k]+g*A[k-1])%p;B[k]=(B[k]+h*B[k-1])%p;}}
  for(let k=p-1;k<=d;k+=p)if(B[k]!==0)return;
}survivors.push(u.map(i=>i%period));return;}
const x=gaps[j];for(let v=x.g||x.min;v<=(x.g||x.min+period-1);v++){u.push(u.at(-1)+v);walk(j+1);u.pop();}}
walk(0);return {d,period,ps,checked,survivors};}
function valuationsPass(u,v,period,mods){const d=u.length;
for(const [p,c] of mods){const mod=p**c,A=Array(d+1).fill(0),B=A.slice();A[0]=B[0]=1;
 for(let i=0;i<d;i++){const x=2**(u[i]%period)%mod,y=2**(v[i]%period)%mod;
 for(let j=i+1;j>0;j--){A[j]=(A[j]+x*A[j-1])%mod;B[j]=(B[j]+y*B[j-1])%mod;}}
 const val=n=>{let z=0;while(z<c&&n%p===0){n/=p;z++;}return z;};
 for(let j=1;j<=d;j++){const av=val(A[j]),bv=val(B[j]);
 if((j+1)%p===0 && bv<Math.min(c,val(j+1)+av))return false;
 if((j+3)%p===0 && av<bv)return false;}}
return true;}
function liftHom(d,prior,next,mods,sets){const {shift,gaps}=homogeneousGaps(d),u=[0],out=[];let tries=0;
function walk(i,r){if(i===gaps.length){tries++;if(valuationsPass(u,u.map((a,j)=>a+shift[j]),next,mods))out.push(u.map(a=>a%next));return;}
 const g=gaps[i];for(let h=g.g||g.min;h<=(g.g||g.min+next-1);h++)if((u.at(-1)+h)%prior===r[i+1]){u.push(u.at(-1)+h);walk(i+1,r);u.pop();}}
for(const r of sets)walk(0,r);return {d,prior,next,mods,tries,out};}
function brute3(a){const n=a.length,d=a.reduce((x,y)=>x+y,0),s=new Int8Array(d+1),t=new Int8Array(d+1);
 for(let mask=0;mask<1<<(n-1);mask++){s.fill(0);t.fill(0);let v=[1];for(let i=1;i<n;i++)v.push(mask>>(i-1)&1?1:-1);
  for(let i=0;i<n;i++){s[a[i]]+=v[i];for(let j=0;j<i;j++)t[a[i]+a[j]]+=v[i]*v[j];}
  for(let w=0;w<3;w++){let ok=true;for(let j=1;j<=d;j++)if((w*s[j]+2*t[j])%3){ok=false;break;}if(ok)return true;}}
return false;}
module.exports={admissibleSlopes,modThree,liftResidue,homo,liftHom,brute3};
if(require.main===module){const rows=[];for(let d=7;d<=127;d++){const all=admissibleSlopes(7,d);const c=all.filter(modThree);for(const a of all)if(modThree(a)!==brute3(a))throw Error('direct sign disagreement');const b=c.filter(a=>liftResidue(a,4,[3,5]).hit);rows.push({d,count:all.length,mod3:c.length,mod5:b.length,survivors:b.filter(a=>liftResidue(a,3,[7]).hit)});}const a=homo(15,4,[3,5]);const b=liftHom(15,4,4,[[3,1],[5,1]],a.survivors);const h=liftHom(15,4,12,[[3,2],[5,1],[7,1],[13,1]],b.out);console.log(JSON.stringify({rows,homogeneous:{four:a,lift:h}}));}
