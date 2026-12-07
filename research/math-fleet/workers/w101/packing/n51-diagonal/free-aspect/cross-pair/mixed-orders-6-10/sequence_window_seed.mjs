// Choose the least-spilling corner window on an already verified sequence-pair
// placement. A window-clamped pose supplies centers for exact interval searches.
export function seedWindow(side, coordinates) {
  const right=Math.max(...coordinates.map(t=>t[1]+t[3]));
  const upper=Math.max(...coordinates.map(t=>t[2]+t[4]));
  let best=null;
  for(const x of [0,Math.max(0,right-side)])for(const y of [0,Math.max(0,upper-side)]) {
    let outside=0;
    for(const [,u,v,w,h] of coordinates) {
      const iw=Math.max(0,Math.min(u+w,x+side)-Math.max(u,x));
      const ih=Math.max(0,Math.min(v+h,y+side)-Math.max(v,y));
      outside+=w*h-iw*ih;
    }
    if(best===null||outside<best.outside)best={x,y,outside};
  }
  const poses=coordinates.map(([k,x,y,w,h])=>[k,
    Math.min(side-w,Math.max(0,x-best.x)),Math.min(side-h,Math.max(0,y-best.y)),w,h]);
  return {...best,poses};
}
