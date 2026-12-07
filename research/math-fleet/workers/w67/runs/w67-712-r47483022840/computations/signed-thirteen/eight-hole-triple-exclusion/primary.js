function eightOneTriple(){
 const pop=m=>{let s=0;while(m){s++;m&=m-1;}return s;},low=7,high=248,bits=z=>Array.from({length:8},(_,i)=>i).filter(i=>z>>i&1);
 const group=(N)=>{const out=[];for(let ab=0;ab<=N;ab++)for(let a=0;a<=N-ab;a++)for(let b=0;b<=N-ab-a;b++){const c=[...Array(ab).fill(3),...Array(a).fill(1),...Array(b).fill(2),...Array(N-ab-a-b).fill(0)];out.push(c);}return out;};
 const rows=[],seen=new Set(),stats={root:0,raw:0,prior:0,projection:0,coverage:0};
 function permute5(b){const out=[];function go(p,left){if(!left.length){out.push(p);return;}for(const e of left)go(p.concat(e),left.filter(v=>v!==e));}go([],b);return out;}
 const first=permute5([0,1,2]),rest=permute5([3,4,5,6,7]);const perms=first.flatMap(p=>rest.map(q=>p.concat(q)));
 const P=[];for(let i=3;i<8;i++)for(let j=3;j<i;j++)P.push(1<<i|1<<j);
 function completed(A,B,E,left){
 const isolates=10-E.length-left.reduce((a,b)=>a+b,0);if(isolates<0)return;
 stats.raw++;const signature=[A,B,7,...E,...left.flatMap((num,i)=>Array(num).fill(1<<i)),...Array(isolates).fill(0)];
 const h=signature.map(pop),holes=Array.from({length:8},(_,l)=>signature.reduce((m,t,v)=>m|((t>>l&1)<<v),0));if(new Set(holes).size!==8)return;
 const M=E.length+3,forced=new Set(),isHole=new Set(holes),forbidden=new Set(holes),cap=[66,67,68,69,70,68,69,68,67]; // F10 upper at that hole count. E74/H5 is absent.
 for(let i=2;i<M;i++)for(let j=i+1;j<M;j++)for(let v=0;v<13;v++)if(v!==i&&v!==j){
 const t=1<<i|1<<j|1<<v,hh=8-pop(signature[i]|signature[j]|signature[v]),s=v<2?1:0;
 let req=68+s-cap[hh];if(i===2){req=Math.max(req,s);if(pop(signature[v]&~(signature[i]|signature[j]))===2)req=Math.max(req,1+s);}
 if(req>1||isHole.has(t)&&req> -1){stats.prior++;return;}if(req===1)forced.add(t);
 if(v>=M||v<2){const c1=6+pop(signature[i]&signature[j]),c2=6+s+pop(signature[i]&signature[v]),c3=6+s+pop(signature[j]&signature[v]);if(c1+c2+c3>23)forbidden.add(t);}
 else if(18+pop(signature[i]&signature[j])+pop(signature[i]&signature[v])+pop(signature[j]&signature[v])>23)forbidden.add(t);
 }
 if([...forced].some(t=>forbidden.has(t))){stats.projection++;return;}
 for(const t of forced)for(let v=0;v<13;v++)if(!(t>>v&1)){let complete=true;for(let x=t;x;x&=x-1)if(!forced.has((t^(x&-x))|1<<v))complete=false;if(complete){stats.projection++;return;}}
 let key=null;for(const perm of perms){const tr=m=>bits(m).reduce((w,i)=>w|1<<perm[i],0),aa=tr(A),bb=tr(B),e=E.map(tr).sort((a,b)=>a-b).join(".");
 const s=Math.min(aa,bb)+"/"+Math.max(aa,bb)+"/"+e;if(key===null||s<key)key=s;
 }if(seen.has(key))return;seen.add(key);rows.push({A,B,signatures:signature,holes,forced:[...forced],forbidden:[...forbidden]});
 }
 for(const G of group(3))for(const J of group(5)){const c=G.concat(J),A=c.reduce((m,z,i)=>m|((z&1)<<i),0),B=c.reduce((m,z,i)=>m|((z>>1&1)<<i),0);
 if(pop(A&high)>2||pop(B&high)>2||pop(A&7)>2||pop(B&7)>2)continue;
 const left=c.map((m,i)=>3-pop(m)-(i<3?1:0));if(left.some(v=>v<0))continue;stats.root++;
 const want=11-pop(A)-pop(B),edges=[];
 function rec(k){if(k===P.length){if(edges.length>=want)completed(A,B,edges,left);return;}
 if(edges.length+Math.floor(left.slice(3).reduce((a,b)=>a+b,0)/2)<want)return;
 const e=P[k],[i,j]=bits(e),cap=Math.min(left[i],left[j],10-edges.length);rec(k+1);for(let n=1;n<=cap;n++){edges.push(e);left[i]--;left[j]--;rec(k+1);}for(let n=0;n<cap;n++){edges.pop();left[i]++;left[j]++;}
 }rec(0);
 }return {stats,rows};
}
console.log(JSON.stringify(eightOneTriple()));
