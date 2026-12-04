import assert from "node:assert/strict";
import fs from "node:fs";
import {Strip,cornerSets,coordinates,digest,readMasks} from "../direct-cap/cap.mjs";

function packedCorners(masks) {
 const low=new Int32Array(256), high=new Int32Array(256);
 for(let i=0;i<masks.length;i++)for(const [r,c] of masks[i]) {
   if(i<32)low[16*r+c] |= 1<<i; else high[16*r+c] |= 1<<(i-32);
 }
 const data=[[],[],[],[],[]], hiAll=(1<<28)-1;
 for(let i=0;i<256;i++)for(let j=i+1;j<256;j++){
   const l=~(low[i]|low[j]),h=hiAll&~(high[i]|high[j]);
   if(!l&&!h)data[2].push(i+256*j);
   for(let k=j+1;k<256;k++){
     const lk=l&~low[k],hk=h&~high[k],q=i+256*j+65536*k;
     if(!lk&&!hk)data[3].push(q);
     for(let n=k+1;n<256;n++)if(!(lk&~low[n])&&!(hk&~high[n]))data[4].push(q+16777216*n);
   }
 }
 return data;
}
function applyLocal(req,k,packed,n,mirror) {
 for(let i=0;i<n;i++){
  const x=packed&255;packed>>>=8;
  const r=x>>4,c=x&15;if(r<k) req[mirror?32-c:c] &= ~(1<<r);
 }
}
function filterTargets(st,idx,make,w,closed,ceiling=0) {
 const full=st.full,states=[[0],[]],names=new Map([["0",0],["",1]]),cache=new Map;
 let total=1, peak=1;
 function step(id,tgt,last) {
  const key=(id*(full+1)+tgt)*2+Number(last);
  if(cache.has(key))return cache.get(key);const ns=new Set;
  for(const s of states[id])st.moves(tgt,last,s,(j)=>ns.add(j));
  const ar=[...ns].sort((a,b)=>a-b), name=ar.join();
  let pos=names.get(name);
  if(pos===undefined){pos=states.length;states.push(ar);names.set(name,pos);peak=Math.max(peak,ar.length);total+=ar.length}
  cache.set(key,pos);return pos;
 }
 const kept=[];for(const i of idx){const req=make(i);let id=0;
 for(let c=0;c<w&&id!==1;c++)id=step(id,req[c],closed&&c>=w-2);
 if(id!==1)kept.push(i)}
 return {kept,states:states.length,total,peak};
}

function catalogue(oldPath, liftedPath, mode, output) {
    const masks=[...readMasks(oldPath,"2c51d0e8e1e1ccf37f7f2bbb55428671bbbb6518d001606cba26e68a20a4c662"),
                 ...readMasks(liftedPath,"af1226c72798a25c1c290dc8e3d5280815309bfe9bedc0604721e649225d0754")];
    let final = [];
    const history=[];
    if (mode === "23") {
        const sets=cornerSets(masks), candidates=[];
        for(const left of sets.pairs) for(const right of sets.triples) for(let r=0;r<16;r++)
            candidates.push([...coordinates(left,false),...coordinates(right,true),[r,16]]);
        assert.equal(candidates.length,215808);
        let good=candidates.map((_,i)=>i);
        for(let k=1;k<=16;k++) {
            const strip=new Strip(k), result=strip.filter(good,candidates);
            good=result.keep;
            history.push({stage:"full",k,count:good.length,distinct_sets:result.distinct_sets,peak:result.peak});
        }
        final=good.map(i=>candidates[i]);
    } else {
        assert(mode==="24" || mode==="33");
        const all=packedCorners(masks);
        assert.deepEqual([all[2].length,all[3].length,all[4].length],[4,3372,674284]);
        let triples=all[3],quads=all[4];
        for(let k=1;k<=9;k++) {
            const strip=new Strip(k);
            for(const n of [3,4]) {
                const input=n===3?triples:quads;
                const result=filterTargets(strip,input,p=>{
                    const req=new Uint32Array(16).fill(strip.full);
                    applyLocal(req,k,p,n,false);
                    return req;
                },16,false);
                if(n===3) triples=result.kept; else quads=result.kept;
                history.push({stage:"open_corner",holes:n,k,count:result.kept.length,distinct_sets:result.states,peak:result.peak});
            }
        }
        const left=mode==="24"?all[2]:triples, right=mode==="24"?quads:triples;
        const nLeft=mode==="24"?2:3, nRight=mode==="24"?4:3;
        let active=[];
        for(let i=0;i<left.length;i++)
            for(let j=mode==="33"?i:0;j<right.length;j++)active.push(i*right.length+j);
        for(let k=1;k<=16;k++) {
            const strip=new Strip(k);
            const result=filterTargets(strip,active,index=>{
                let req=new Uint32Array(33).fill(strip.full);
                applyLocal(req,k,left[Math.floor(index/right.length)],nLeft,false);
                applyLocal(req,k,right[index%right.length],nRight,true);
                return req;
            },33,true);
            active=result.kept;
            history.push({stage:"full",k,count:active.length,distinct_sets:result.states,peak:result.peak});
        }
        const unpack=(p,n,mirror)=>{
            const v=[];for(let i=0;i<n;i++){const x=p&255;p>>>=8;v.push([x>>4,mirror?32-(x&15):x&15]);}
            return v;
        };
        final=active.map(i=>[...unpack(left[Math.floor(i/right.length)],nLeft,false),
                             ...unpack(right[i%right.length],nRight,true)]);
    }
    assert.equal(final.length,{23:9,24:311,33:318}[mode]);
    fs.writeFileSync(output,JSON.stringify({mode,history,profiles:final})+"\n");
}

function project(input,output) {
    const data=JSON.parse(fs.readFileSync(input,"utf8")),strip=new Strip(16),all=new Set();
    let occurrences=0,largest=0,peak=0;
    for(const h of data.profiles) {
        const one=strip.interfaces(h);
        for(const m of one.masks) all.add(m);
        occurrences+=one.masks.length;
        largest=Math.max(largest,one.masks.length);
        peak=Math.max(peak,...one.viable_counts);
    }
    fs.writeFileSync(output,[...all].sort().join("\n")+"\n");
    console.log(JSON.stringify({profiles:data.profiles.length,distinct:all.size,occurrences,largest,peak,
        mask_sha256:digest(fs.readFileSync(output))}));
}
if(process.argv[2]==="catalogue") catalogue(...process.argv.slice(3));
else if(process.argv[2]==="project") project(...process.argv.slice(3));
else throw new Error("expected catalogue or project");
