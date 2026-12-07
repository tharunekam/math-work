function traceBoundaries(side, labels, walls, maximumNodes=1500, keep=false) {
 const bits=labels.map((_,i)=>1n<<BigInt(i)), widths=labels.flatMap(k=>[k,k+1]), heights=labels.flatMap(k=>[k+1,k]);
 const n=labels.length, all=(1n<<BigInt(n))-1n, transverse=new Int8Array(n), expected=new Int16Array(n).fill(-1), far=new Int16Array(n).fill(-1);
 const root=walls[0],target=walls[1],wallsY=walls.slice(2);
 for(const [a,wall]of wallsY.entries())for(const normal of wall){const i=normal>>1;if(transverse[i])throw Error('opposed faces intersect');transverse[i]=1<<a;expected[i]=normal^1;}
 const deadline=Array.from({length:side+1},()=>[]);for(const c of target){far[c>>1]=c;deadline[side-widths[c]].push(c);}
 const next=new Int16Array(side+1),ends=new Uint8Array(side+1);let used=0n,raw=0;
 function put(x,c){const i=c>>1,y=x+widths[c];next[y]+=heights[c];if(transverse[i])ends[y]|=transverse[i];}
 function pop(x,c){const i=c>>1,y=x+widths[c];next[y]-=heights[c];if(transverse[i])ends[y]^=transverse[i];}
 for(const c of root){const i=c>>1;if((transverse[i]&&expected[i]!==c)||far[i]>=0)throw Error('root orientation');put(0,c);used|=bits[i];raw+=heights[c];}
 if(raw!==side||root.filter(c=>transverse[c>>1]===1).length!==1||root.filter(c=>transverse[c>>1]===2).length!==1)throw Error('corner incidence');
 const out={nodes:0,status:"exhausted",projection:null},trail=[[0,root]],memo=new Set();
 function visit(start,occupied){
  let x=start;while(x<side&&!next[x]&&!deadline[x].length)x++;
  if(x===side){if(occupied===all&&next[side]===side&&ends[side]===3){out.status='projection';if(keep)out.projection=trail.map(([p,a])=>[p,a.slice()]);return true;}return false;}
  if(out.nodes>=maximumNodes){out.status='limit';return true;}out.nodes++;
  let key=occupied.toString(36)+':';for(let j=x;j<=side;j++)if(next[j])key+=String.fromCharCode(j,next[j],ends[j]);if(memo.has(key))return false;
  let need=next[x],edges=ends[x],newUsed=occupied;const required=deadline[x],candidates=[];
  for(const c of required){let i=c>>1,wall=transverse[i];if((newUsed&bits[i])||(wall&&(!(edges&wall)||expected[i]!==c)))return false;
   newUsed|=bits[i];need-=heights[c];edges^=wall;}
  if(need<0)return false;
  for(let i=0;i<n;i++)if(!(newUsed&bits[i])){const k=labels[i];if(x+k>side)return false;
   if(far[i]>=0){if(x+widths[far[i]]>side)return false;continue;}
   const choices=[];for(const c of[2*i,2*i+1])if(x+widths[c]<side&&heights[c]<=need&&(!transverse[i]||((transverse[i]&edges)&&expected[i]===c)))choices.push(c);
   if(choices.length)candidates.push([i,choices]);}
  const suffix=Array(candidates.length+1);suffix[candidates.length]=1n;const mask=(1n<<BigInt(need+1))-1n;
  for(let j=candidates.length-1;j>=0;j--){const old=suffix[j+1];let v=old;for(const c of candidates[j][1])v|=old<<BigInt(heights[c]);suffix[j]=v&mask;}
  const selected=required.slice();function choose(at,d,active,u){if(!d){if(active)return false;
    for(const c of selected)put(x,c);trail.push([x,selected.slice()]);const stop=visit(x+1,u);trail.pop();for(const c of selected)pop(x,c);return stop;}
   if(at===candidates.length||!(suffix[at]&(1n<<BigInt(d))))return false;
   const [i,options]=candidates[at],wall=transverse[i];for(const c of options){if(heights[c]>d||(wall&&!(wall&active)))continue;selected.push(c);if(choose(at+1,d-heights[c],active^wall,u|bits[i]))return true;selected.pop();}
   return choose(at+1,d,active,u);}
  const found=choose(0,need,edges,newUsed);if(!found){if(memo.size>16000)memo.clear();memo.add(key);}return found;}
 visit(1,used);return out;}
export {traceBoundaries};
