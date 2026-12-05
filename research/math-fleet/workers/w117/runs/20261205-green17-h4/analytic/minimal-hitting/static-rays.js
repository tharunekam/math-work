function rayBlock(start,length){
 const red=[],blue=[],pair=[];
 for(let d=1;d<=138;d++)for(let a=0;a+2*d<278;a++)red.push([-a-1,-a-d-1,-a-2*d-1]);
 for(let d=1;d<=17;d++)for(let a=0;a+16*d<278;a++)blue.push(Array.from({length:17},(_,i)=>a+1+i*d));
 for(let d=1;d<140;d++)pair.push([-(279-2*d),-(279-d)]);
 const rows=[...red,...blue,...pair],neg=Array.from({length:557},()=>[]);
 rows.forEach((r,id)=>{for(const v of r)neg[278-v].push(id)});
 function cases(right){const out=[];for(let p=right?2:0;p<17;p++)for(let d=1;d<=17;d++)if(p%d+16*d<278){const u=[],x=n=>1+(right?277-n:n);u.push(x(p));for(let i=0;i<p;i++)u.push(-x(i));for(let j=0;j<17;j++)if(p%d+j*d!==p)u.push(-x(p%d+j*d));out.push([p,d,[...new Set(u)].sort((a,b)=>a-b)])}return out}
const L=cases(false),R=cases(true),c=[0,0,0,0,0],excluded=[],per=[];for(let i=start;i<Math.min(start+length,L.length);i++){let open=0;for(let j=0;j<R.length;j++){const a=new Int8Array(279);let kind=0,cl=null;const rr=[];function mark(v){let x=Math.abs(v),t=v>0?1:-1;if(a[x]===-t){kind=1;cl=v}if(t>0&&a[x]!==1)rr.push(x);a[x]=t}
 const l=L[i],r=R[j];for(const v of l[2])mark(v);for(const v of r[2])mark(v);
 if(l[0]<l[1]&&l[0]+17*l[1]<278)mark(1+l[0]+17*l[1]);if(r[0]<r[1]&&r[0]+17*r[1]<278)mark(278-r[0]-17*r[1]);
 if(!kind)scan:for(const x of rr)for(const y of rr){if(x<y&&2*y-x<=278&&a[2*y-x]===1){kind=2;cl=[x,y,2*y-x];break scan}}
 if(!kind)for(const x of rr)if(2*x-279>=1&&a[2*x-279]===1){kind=4;cl=[2*x-279,x];break}
 if(!kind)for(let u=0;u<blue.length;u++){let yes=true;for(const v of blue[u])if(a[v]!==-1){yes=false;break}if(yes){kind=3;cl=u;break}}
 c[kind]++;if(!kind)open++;else excluded.push([i,j,kind,cl]);}per.push([L[i][0],L[i][1],open])}return {c,excluded,per,L:L.length,R:R.length}}
const r=rayBlock(0,278);require("node:fs").writeFileSync(process.argv[2],JSON.stringify(r)+"\n");console.log(JSON.stringify(r.c));
