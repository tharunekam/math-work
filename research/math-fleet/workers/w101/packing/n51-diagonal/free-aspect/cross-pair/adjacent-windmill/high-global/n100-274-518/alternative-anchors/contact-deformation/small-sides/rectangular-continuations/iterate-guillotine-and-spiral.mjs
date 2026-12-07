import fs from 'node:fs';
const slice=(ids,side,limit=250000,donors=[])=>{
 const rows=[],keys=new Set(),axes=new Map(),squares=[];
 function add(w,h,mask,how){if(w>side||h>side)return false;if(w>h)[w,h]=[h,w];const key=w+'/'+h+'/'+mask.toString(16);if(keys.has(key))return false;keys.add(key);let j=rows.length;rows.push({w,h,mask,how});if(w===h)squares.push(j);return true;}
 for(const k of ids)add(k,k+1,1n<<BigInt(k-1),[k]);for(const d of donors)add(d[0],d[1],BigInt("0x"+d[2]),["known",d[2]]);let attempts=0,disjoint=0,capped=false;
 for(let i=0;i<rows.length;i++){if(rows.length>limit){capped=true;break;}const r=rows[i];const ori=(r.w===r.h)?[[r.w,r.h]]:[[r.w,r.h],[r.h,r.w]];
  for(const [h,w] of ori){const bucket=axes.get(h)||[];
   for(const [j,u] of bucket){attempts++;const b=rows[j];if(w+u>side||(r.mask&b.mask))continue;disjoint++;add(h,w+u,r.mask|b.mask,[i,j,h,w,u]);}
   bucket.push([i,w]);axes.set(h,bucket);}}
 const roots=squares.map(i=>[rows[i].w,rows[i].mask.toString(16),i]);
 return {rows:rows.length,attempts,disjoint,capped,roots,dag:rows.map(r=>[r.w,r.h,r.mask.toString(16),r.how])};
};
const spiral=(src,side)=>{
 const rows=src.dag.map(([w,h,k,how])=>({w,h,mask:BigInt('0x'+k),how})),axes=new Map(),dims=new Map(),known=new Set(rows.map(o=>o.w+'/'+o.h+'/'+o.mask.toString(16)));
 const orient=rows.flatMap((r,i)=>r.w===r.h?[[r.w,r.h,i]]:[[r.w,r.h,i],[r.h,r.w,i]]);
 for(const r of orient){const [w,h]=r;const k=w+','+h;if(!dims.has(k))dims.set(k,[]);dims.get(k).push(r);if(!axes.has(w))axes.set(w,[]);axes.get(w).push(r);}
 const out=[],layout=new Map();let tests=0,complete=0;
 for(const [cw,ch,ci] of orient)for(const [lw,lh,li] of orient){const c=rows[ci],l=rows[li],bottomHeight=lh-ch,topWidth=lw+cw;
 if(lh<=ch||topWidth>side||(c.mask&l.mask))continue;
 for(const [h,bw,bi] of axes.get(bottomHeight)||[]){const W=lw+bw,rw=bw-cw,b=rows[bi];
 if(rw<=0||W>side||((c.mask|l.mask)&b.mask))continue;
 for(const [tw,th,ti]of axes.get(topWidth)||[]){const H=lh+th,t=rows[ti];tests++;if(H>side||((c.mask|l.mask|b.mask)&t.mask))continue;
 for(const [rw2,rh,ri] of dims.get(rw+','+(th+ch))||[]){const r=rows[ri];if(r.mask&(c.mask|l.mask|b.mask|t.mask))continue;complete++;const m=c.mask|l.mask|b.mask|t.mask|r.mask;const tag=Math.min(W,H)+'/'+Math.max(H,W)+'/'+m.toString(16);if(known.has(tag)||layout.has(tag))continue;
 layout.set(tag,[W,H,m.toString(16),[[ci,lw,bottomHeight,cw,ch],[li,0,0,lw,lh],[bi,lw,0,bw,bottomHeight],[ti,0,lh,topWidth,th],[ri,lw+cw,bottomHeight,rw,th+ch]]]);}
 }}}
 return {tests,complete,rows:[...layout.values()]};
};
const input=JSON.parse(fs.readFileSync('six-rectangular-guides.json','utf8'));
for(const owner of input.owners){
 const first=BigInt('0x'+owner.mask),ids=Array.from({length:100},(_,i)=>i+1).filter(k=>!(first>>BigInt(k-1)&1n));let donors=owner.rectangles.slice();
 for(let round=0;;round++){
  const rects=slice(ids,470,10000,donors);if(rects.capped)throw Error('cap');
  const next=spiral(rects,470);console.log(owner.mask,round,rects.rows,next.tests,next.complete,next.rows.length,JSON.stringify(rects.roots));
  if(!next.rows.length)break;donors=donors.concat(next.rows);
 }
}
