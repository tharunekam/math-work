function rayBlock(start,length){
 const red=[],blue=[],pair=[];
 for(let d=1;d<=138;d++)for(let a=0;a+2*d<278;a++)red.push([-a-1,-a-d-1,-a-2*d-1]);
 for(let d=1;d<=17;d++)for(let a=0;a+16*d<278;a++)blue.push(Array.from({length:17},(_,i)=>a+1+i*d));
 for(let d=1;d<140;d++)pair.push([-(279-2*d),-(279-d)]);
 const rows=[...red,...blue,...pair],neg=Array.from({length:557},()=>[]);
 rows.forEach((r,id)=>{for(const v of r)neg[278-v].push(id)});
 function cases(right){const out=[];for(let p=right?2:0;p<17;p++)for(let d=1;d<=17;d++)if(p%d+16*d<278){const u=[],x=n=>1+(right?277-n:n);u.push(x(p));for(let i=0;i<p;i++)u.push(-x(i));for(let j=0;j<17;j++)if(p%d+j*d!==p)u.push(-x(p%d+j*d));out.push([p,d,[...new Set(u)].sort((a,b)=>a-b)])}return out}
 const L=cases(false),R=cases(true);
 function propagate(input) {const a=new Int8Array(279), queue=[];let n=0,leaf=-1;
 for(const v of input){const sign=(v>0?1:-1),i=Math.abs(v);if(a[i]===-sign) {leaf=-2;break}if(a[i]===0){a[i]=sign;queue.push(v)}}
 if(leaf===-1) loop:for(let i=0;i<queue.length;i++)for(const id of neg[278+queue[i]]){let last=0; for (const v of rows[id]){const truth=a[Math.abs(v)]*(v>0?1:-1);if(truth===1){last=Infinity;break}if(truth===0){if(last){last=Infinity;break}last=v}}
 if(last===Infinity)continue;if(last===0){leaf=id;break loop}a[Math.abs(last)]=last>0?1:-1;queue.push(last);n++}
 return {n,leaf,queue}}
 const c=[0,0,0,0,0],excluded=[],per=[];
 for (let i=start;i<Math.min(start+length,L.length);i++){let open=0;
 for(let j=0;j<R.length;j++){const {n,leaf}=propagate([...L[i][2],...R[j][2]]);const kind=leaf===-1?0:leaf===-2?1:leaf<red.length?2:leaf<red.length+blue.length?3:4;c[kind]++;if(leaf!==-1)excluded.push([i,j,leaf,n]);else open++}
 per.push([L[i][0],L[i][1],open])}return {first:start,length:per.length,L:L.length,R:R.length,c,per,excluded}
}
const fs=require("node:fs");const full=rayBlock(0,278);fs.writeFileSync(process.argv[2],JSON.stringify(full)+"\n");console.log(JSON.stringify({left:full.L,right:full.R,categories:full.c,eliminated:full.excluded.length}));
