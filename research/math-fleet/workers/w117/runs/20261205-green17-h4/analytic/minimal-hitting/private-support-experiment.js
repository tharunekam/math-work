function rayBlock(start,length){
 const red=[],blue=[],pair=[];
 for(let d=1;d<=138;d++)for(let a=0;a+2*d<278;a++)red.push([-a-1,-a-d-1,-a-2*d-1]);
 for(let d=1;d<=17;d++)for(let a=0;a+16*d<278;a++)blue.push(Array.from({length:17},(_,i)=>a+1+i*d));
 for(let d=1;d<140;d++)pair.push([-(279-2*d),-(279-d)]);
 const rows=[...red,...blue,...pair],neg=Array.from({length:557},()=>[]);
 rows.forEach((r,id)=>{for(const v of r)neg[278-v].push(id)});
 function cases(right){const out=[];for(let p=right?2:0;p<17;p++)for(let d=1;d<=17;d++)if(p%d+16*d<278){const u=[],x=n=>1+(right?277-n:n);u.push(x(p));for(let i=0;i<p;i++)u.push(-x(i));for(let j=0;j<17;j++)if(p%d+j*d!==p)u.push(-x(p%d+j*d));out.push([p,d,[...new Set(u)].sort((a,b)=>a-b)])}return out}
 const L=cases(false),R=cases(true),inBlue=Array.from({length:279},()=>[]);for(const r of blue)for(const v of r)inBlue[v].push(r);
 function propagate(input) {const a=new Int8Array(279), queue=[];let n=0,leaf=-1,unitsViaPrivate=0;
 function assign(v){let x=Math.abs(v),t=v>0?1:-1;if(a[x]===-t)return false;if(!a[x]){a[x]=t;queue.push(v)}return true}
 for(const v of input)if(!assign(v)){return {n,leaf:-2,unitsViaPrivate}}
 let seen=0;
 while(leaf===-1){for(;seen<queue.length&&leaf===-1;seen++)for(const id of neg[278+queue[seen]]){let last=0;for(const v of rows[id]){const truth=a[Math.abs(v)]*(v>0?1:-1);if(truth===1){last=Infinity;break}if(!truth){if(last){last=Infinity;break}last=v}}if(last===Infinity)continue;if(!last){leaf=id;break}assign(last);n++}
 if(leaf!==-1)break;
 let change=false;
 for(let x=1;x<=278;x++){if(a[x]<0)continue;let common=null,any=false;for(const row of inBlue[x]){let other=false;for(const y of row)if(y!==x&&a[y]===1){other=true;break}if(other)continue;any=true;if(!a[x])break;
 if(common===null)common=row.filter(y=>y!==x&&a[y]===0);else common=common.filter(y=>row.includes(y));if(common.length===0)break}
 if(!any){if(a[x]===1){leaf=rows.length+x;break}assign(-x);n++;unitsViaPrivate++;change=true}
 else if(a[x]===1&&common?.length){for(const z of common){if(!a[z]){assign(-z);n++;unitsViaPrivate++;change=true}}}}
 if(!change)break;
 }
 return {n,leaf,unitsViaPrivate}}
 const c=[0,0,0,0,0,0],excluded=[],per=[];let totalPrivate=0;
 for (let i=start;i<Math.min(start+length,L.length);i++){let open=0;
 for(let j=0;j<R.length;j++){const {n,leaf,unitsViaPrivate}=propagate([...L[i][2],...R[j][2]]);totalPrivate+=unitsViaPrivate;const kind=leaf===-1?0:leaf===-2?1:leaf<red.length?2:leaf<red.length+blue.length?3:leaf<rows.length?4:5;c[kind]++;if(leaf!==-1)excluded.push([i,j,leaf,n]);else open++}
 per.push([L[i][0],L[i][1],open])}return {first:start,length:per.length,L:L.length,R:R.length,c,per,excluded,totalPrivate}
}
const r=rayBlock(0,278);console.log(JSON.stringify({c:r.c,additionalPrivateUnits:r.totalPrivate}));
