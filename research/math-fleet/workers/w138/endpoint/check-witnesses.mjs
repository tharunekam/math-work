import { readFileSync } from 'node:fs';

function verifyEndpoint(entry) {
  const vertices = Array.from({length:15}, (_,i)=>i+1);
  function tuples(v,k){
    if (k===0) return [[]];
    return v.flatMap((p,i)=>tuples(v.slice(i+1),k-1).map(t=>[p,...t]));
  }
  const pairs=tuples(vertices,2), triples=tuples(vertices,3);
  const digits=BigInt('0x'+entry.orientation).toString(2).padStart(triples.length,'0');
  if (digits.length!==455) throw Error('wrong orientation width');
  const colors=new Map(triples.map((t,i)=>[String(t),digits[i]==='1']));
  const bit=(...t)=>{const v=colors.get(String(t));if(v===undefined) throw Error('undefined triple'); return v};
  const pins=[[6,7,8,1],[7,8,9,0],[6,7,9,0],[6,8,9,0],[4,5,6,0],[7,10,11,0],[5,7,9,0]];
  for (const [a,b,c,v] of pins) {
    const actual=entry.omitted===0?bit(a,b,c):bit(15-c,15-b,15-a);
    if (Number(actual)!==v) throw Error('pin mismatch');
  }
  const edges=new Map(pairs.map(p=>[String(p),new Map]));
  const connect=(p,q,s)=>{const e=edges.get(String(p));if (!e.has(String(q))) e.set(String(q),s)};
  for (const [a,b,c] of triples) {
    let order=[[a,b],[a,c],[b,c]];
    if(!bit(a,b,c)) order.reverse();
    for(let i=0;i<2;i++) connect(order[i],order[i+1],['packet',a,b,c,bit(a,b,c)]);
  }
  const endpoints=new Set, start=new Map, end=new Map;
  for(let n=3;n<=6;n++) for(const arm of tuples(vertices,n)) {
    const signs=tuples(arm,3).map(t=>bit(...t));
    if (n===4 && signs.slice(1).filter((b,i)=>b!==signs[i]).length>1) throw Error('packet');
    if (signs.some(b=>b!==signs[0])) continue;
    const color=signs[0];
    if(n>=(color?5:6)) throw Error('forbidden monochromatic set');
    endpoints.add(String([color,n,arm[0],arm.at(-1)]));
    if((color&&n===4)||(!color&&n===5)){
      const units=color?end:start, key=String(arm.slice(0,2));
      if(!units.has(key)) units.set(key,arm);
    }
  }
  if(!start.size) throw Error('old false-five missing');
  for(const [i,j] of pairs) if([[4,4],[3,5]].some(([r,b])=>endpoints.has(String([true,r,i,j]))&&endpoints.has(String([false,b,i,j])))) throw Error('existing joined pair');
  function shortest() {
    const previous=new Map([...start].map(([key])=>[key,null])), queue=[...previous.keys()];
    for (let i=0;i<queue.length;i++) {
      const p=queue[i];
      if(end.has(p)) {
        const path=[]; let last=p;
        while(previous.get(last)!==null) {
          const prev=previous.get(last); path.push([prev,last,edges.get(prev).get(last)]); last=prev;
        }
        return {start:start.get(last),end:end.get(p),path:path.reverse()};
      }
      for (const q of edges.get(p).keys()) if(!previous.has(q)) {previous.set(q,p);queue.push(q);}
    }
    return null;
  }
  const packet=shortest();
  for(const h of vertices) {
    const inner=vertices.filter(i=>i<h), p=tuples(inner,2);
    for(const [x,y] of p) if(bit(x,y,h)) for(const [u,v] of p)
      if(!bit(u,v,h)) connect([x,y],[u,v],['joined44',h,x,y,u,v]);
    for(const [u,v,w] of tuples(inner,3)) if(!bit(u,v,w)&&!bit(v,w,h))
      for(const x of inner) connect([x,h],[u,v],['joined35',h,x,u,v,w]);
  }
  const full=shortest();
  if(full===null||full.path.length!==entry.distance||packet!==null) throw Error('distance mismatch');
  return {omitted:entry.omitted,distance:entry.distance,packetDistance:null, ...full};
}

const inputs = JSON.parse(readFileSync(new URL('witnesses.json', import.meta.url), 'utf8'));
for (const witness of inputs) console.log(JSON.stringify(verifyEndpoint(witness)));
