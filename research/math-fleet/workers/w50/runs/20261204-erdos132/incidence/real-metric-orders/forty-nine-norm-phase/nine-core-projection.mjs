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
function orientations(C){
 const F=field7(),{norm,mul,sub,neg,dot,mod}=F,all=Array.from({length:48},(_,i)=>i+1),mu4=all.filter(z=>norm(z)===1&&z<neg(z));
 const scales=[];let used=new Set;for(const u of all){if(used.has(u))continue;scales.push(u);for(let h of all.filter(z=>norm(z)===1))for(let r=1;r<7;r++)used.add(mul(mul(u,h),r))}
 let best=99,models=[],trials=0,totbad=0;
 for(const scale of scales){const dirs=mu4.map(x=>mul(x,scale));for(let omitted=0;omitted<512;omitted++){if(omitted.toString(2).split('1').length!==3)continue;
 const ord=Array.from({length:9},(_,i)=>i).sort((i,j)=>((omitted>>i&1)-(omitted>>j&1))||i-j),init=[0,0,0,0,0,0,0];for(let i=0;i<9;i++)for(let j=0;j<i;j++)init[norm(sub(C[i],C[j]))]=1;
 const assign=Array(9).fill(-1);function rec(l,mx){const sum=mx.reduce((a,b)=>a+b,0);if(sum>7){best=Math.min(best,sum);return}if(l===9){trials++;models.push({scale,omitted,assign:assign.slice(),mx});return}const i=ord[l];for(const d of (omitted>>i&1)?[0]:dirs){let nm=mx.slice();assign[i]=d;for(let ii=0;ii<l;ii++){let j=ord[ii],v=assign[j],w=sub(C[i],C[j]),n=norm(w),u=dot(d,w),u2=dot(v,w);let c=new Set([mod(u+u2),mod(u-u2),mod(-u+u2),mod(-u-u2)]).size;if(d&&v)c=Math.max(c,2);nm[n]=Math.max(nm[n],c)}rec(l+1,nm)}assign[i]=-1}rec(0,init);
 }}return {scales,dirs:mu4,lowerCutoff:best,trials,model0:models[0],orbits:models.length};
}
const cores=nineCores();const grades=cores.reps.map(orientations);if(cores.raw!==36||cores.reps.length!==2||grades.some(x=>x.orbits))throw Error('unexpected residue case');console.log(JSON.stringify({cores,grades},null,2));
