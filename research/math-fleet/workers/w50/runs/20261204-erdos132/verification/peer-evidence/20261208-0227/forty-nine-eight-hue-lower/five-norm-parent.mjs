function field7(){
 const p=7,n=49,mod=x=>(x%7+7)%7,pack=(x,y)=>mod(x)+7*mod(y),x=u=>u%7,y=u=>Math.floor(u/7),add=(u,v)=>pack(x(u)+x(v),y(u)+y(v)),neg=u=>pack(-x(u),-y(u)),sub=(u,v)=>add(u,neg(v)),mul=(u,v)=>pack(x(u)*x(v)-y(u)*y(v),x(u)*y(v)+y(u)*x(v)),norm=u=>mod(x(u)**2+y(u)**2),conj=u=>pack(x(u),-y(u)),dot=(u,v)=>mod(x(u)*x(v)+y(u)*y(v)),inv=u=>{for(let j=1;j<49;j++)if(mul(u,j)===1)return j;throw Error()};
 return {mod,n,pack,x,y,add,neg,sub,mul,norm,conj,dot,inv};
}
function nineCores(){
 const F=field7(),{n,sub,mul,norm,conj,inv}=F,all=Array.from({length:n},(_,i)=>i),out=new Map();
 let raw=0;
 function key(C){let best;for(const o of C)for(const b of C){if(o===b)continue;let a=inv(sub(b,o));for(const fl of [false,true]){let R=C.map(z=>mul(sub(z,o),a)).map(z=>fl?conj(z):z).sort((x,y)=>x-y);const k=R.map(x=>String.fromCharCode(65+x)).join('');if(!best||k<best[0])best=[k,R]}}return best}
 for(let mask=1;mask<64;mask+=2){if(mask.toString(2).split('1').length!==5)continue;const adj=(i,j)=>!!(mask&(1<<(norm(sub(i,j))-1)));function rec(C,P){if(C.length===9){raw++;let [k,v]=key(C);out.set(k,v);return}for(let i=0;i<P.length;i++){if(C.length+P.length-i<9)break;let v=P[i];rec(C.concat([v]),P.slice(i+1).filter(w=>adj(v,w)))}}rec([0,1],all.filter(v=>v!==0&&v!==1&&adj(v,0)&&adj(v,1)))}
 return {raw,reps:[...out.values()]}
}
function normFiveCores(){
 const {sub,norm,mul,conj}=field7(),all=Array.from({length:49},(_,i)=>i),mu=all.filter(u=>norm(u)===1);
 const adj=(i,j)=>norm(sub(i,j))!==1,seen=new Set(),reps=[];const key=C=>C.map(i=>String.fromCharCode(i+65)).join('');
 function save(C){if(seen.has(key(C)))return;reps.push(C.slice());for(let x of C){const D=C.map(y=>sub(y,x));for(let u of mu){let E=D.map(z=>mul(z,u));seen.add(key(E.sort((a,b)=>a-b)));seen.add(key(E.map(conj).sort((a,b)=>a-b)))}}}
 function rec(C,P){if(C.length>=9)save(C);for(let i=0;i<P.length;i++){if(C.length+P.length-i<9)break;rec(C.concat(P[i]),P.slice(i+1).filter(w=>adj(w,P[i])))}}
 rec([0],all.slice(1).filter(i=>adj(0,i)));return reps;
}
function projected(C,k,cut,stop=true){
 const F=field7(),{sub,norm,dot,mul,mod}=F,c=C.length,t=2*k+2-c;if(t<0||t>=c)return null;
 const del=C.map(u=>C.map(v=>sub(u,v))),cl=del.map(r=>r.map(norm)),raw=[1,7,16,19],ph=[1,9],base=new Array(7).fill(0);
 for(let i=0;i<c;i++)for(let j=0;j<i;j++)base[cl[i][j]]=1;
 const st={nodes:0,sol:0,eg:null};
 for(let u of ph){
  const dirs=[0,...raw.map(v=>mul(u,v))],own=C.map((v,i)=>dirs.map(d=>{const a=base.slice();for(let j=0;j<c;j++)if(j!==i&&dot(d,del[i][j]))a[cl[i][j]]=2;return a}));
  const tbl=C.map((v,i)=>C.map((w,j)=>dirs.map((a,h)=>dirs.map((b,l)=>{let A=dot(a,del[i][j]),B=dot(b,del[i][j]);return Math.max(h&&l?2:1,new Set([mod(A+B),mod(A-B),mod(-A+B),mod(-A-B)]).size)}))));
  const ass=Array(c).fill(0),chosen=[];
  function go(pos,mx){
    st.nodes++;if(chosen.length===t){st.sol++;if(!st.eg)st.eg={C,k,t,scale:u,ass:ass.slice(),mx:mx.slice()};return stop}
    let rem=t-chosen.length;
    for(let i=pos;i<=c-rem;i++)for(let d=1;d<=4;d++){
      let m=mx.slice(),s=0;for(let h=1;h<=6;h++){m[h]=Math.max(m[h],own[i][d][h]);s+=m[h]}if(s>k)continue;
      for(let j of chosen){const h=cl[i][j],a=tbl[i][j][d][ass[j]];if(a>m[h]){s+=a-m[h];m[h]=a;if(s>k)break}}if(s>k)continue;
      ass[i]=d;chosen.push(i);if(go(i+1,m))return true;chosen.pop();ass[i]=0;
    }
    return false;
  }
  if(go(0,base))break;
 }return st;
}
const cores=normFiveCores(),counts={},summary={};let surviving=0;
for(const C of cores){counts[C.length]=(counts[C.length]||0)+1;for(let k=7;k<=C.length-2;k++){const x=projected(C,k);const a=summary[C.length+','+k]??=[0,0,0];a[0]++;a[1]+=Number(x.sol>0);a[2]+=x.nodes;surviving+=Number(x.sol>0)}}
if(cores.length!==2762||surviving!==0)throw Error('unexpected projected bank');console.log(JSON.stringify({numberOfCores:cores.length,coresBySize:counts,summary,surviving},null,2));
