/** For each 274-square donor, recover its admissible rectangles and
 * test the retained windmill's holes for a nested five-panel rectangle.
 * The union of the retained raw inventories only removes donors ineligible
 * in every tested hole. Slicing limits are recorded per donor. */
export function nestedPanelSweep(frames,catalogue,slicing,makeIndex,{lower=0,upper=748,panelLimit=12000}={}) {
 const source=catalogue.map(row=>({mask:BigInt('0x'+row[2]),row})),groups=new Map;
 for(const f of frames)if(f.anchor>=lower&&f.anchor<upper){
   if(!groups.has(f.anchor))groups.set(f.anchor,[]);groups.get(f.anchor).push(f);
 }
 const anchors=[],solutions=[];
 for(const [anchor,cases] of groups){
   let union=0n;for(const c of cases)union|=BigInt('0x'+c.mask);
   const available=source.filter(z=>(z.mask&union)===z.mask).map(z=>z.row);
   const panels=slicing(available,518,panelLimit),query=makeIndex(panels.rows);
   const checked=new Map,stats={anchor,retained:cases.length,initial:available.length,
     sliced:panels.rows.length,slicingComplete:panels.complete,queries:0,contacts:0,joins:0,positives:0};
   for(const c of cases){
     const raw=BigInt('0x'+c.mask);
     for(let hole=0;hole<2;hole++){
       const [w,h]=c.sizes[hole].slice().sort((a,b)=>a-b);
       const [a,b]=c.sizes[1-hole].slice().sort((a,b)=>a-b);
       const maxOther=a-(a===b?1:0),forced=raw&(-1n<<BigInt(maxOther));
       const key=w+'/'+h+'/'+c.mask+'/'+forced.toString(16);
       let answers=checked.get(key);
       if(!answers){
         const got=query(w,h,raw,forced);stats.queries++;stats.contacts+=got.contacts;stats.joins+=got.joins;
         answers=got.answers;checked.set(key,answers);
       }
       for(const x of answers){
         stats.positives++;
         const indices=new Set;
         function add(i){if(indices.has(i))return;indices.add(i);const origin=panels.rows[i][3];
           if(origin[0]==='slice'){add(origin[1]);add(origin[2]);}}
         x.panels.forEach(p=>add(p[0]));
         solutions.push({anchor,rank:c.index,hole,size:[w,h],other:[a,b],raw:c.mask,mask:x.mask,
           remaining:(raw^BigInt('0x'+x.mask)).toString(16),placement:x.panels,
           donors:[...indices].sort((u,v)=>u-v).map(i=>[i,...panels.rows[i]])});
       }
     }
   }
   anchors.push(stats);
 }
 return {lower,upper,panelLimit,anchors,solutions};
}
