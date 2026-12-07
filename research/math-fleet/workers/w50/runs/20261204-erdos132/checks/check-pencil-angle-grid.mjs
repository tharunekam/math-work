import assert from "node:assert/strict";

const sub=([x,y],[u,v])=>[x-u,y-v];
const dot=([x,y],[u,v])=>x*u+y*v;
const det=([x,y],[u,v])=>x*v-y*u;
const norm=u=>dot(u,u);
const sq=(u,v)=>norm(sub(u,v));
const axes=[[4,0],[3,4],[-5,7],[1,-6],[-4,-1],[0,5]];
const trials={axes:axes.length,lensSites:0,orderedRays:0,sameRadiusPairs:0,angleInjectivity:0,right:0,left:0};
for (const b of axes) {
  const points=[];
  for(let x=-16;x<=16;x++) for(let y=-16;y<=16;y++) {
    const p=[x,y];
    if(norm(p) && sq(b,p)<=norm(b)) points.push(p);
  }
  trials.lensSites+=points.length;
  const cmp=(x,y)=>Math.sign(det(b,x)*dot(b,y)-det(b,y)*dot(b,x));
  for(const x of points) {
    assert.ok(dot(b,x)>0);
    for(const y of points) {
      assert.ok(norm(b)*det(x,y)===det(b,y)*dot(b,x)-det(b,x)*dot(b,y));
      assert.ok(cmp(x,y)===-Math.sign(det(x,y)));
      trials.orderedRays++;
      if(norm(x)!==norm(y)) continue;
      trials.sameRadiusPairs++;
      if(cmp(x,y)===0) {
        assert.deepEqual(x,y);
        trials.angleInjectivity++;
      }
      for(const v of points) {
        const sum=[x[0]+y[0],x[1]+y[1]];
        assert.ok((sq(v,y)-sq(v,x))*norm(sum)===4*det(x,y)*(det(v,x)+det(v,y)));
        if(cmp(v,x)<=0 && cmp(x,y)<0) {
          assert.ok(sq(v,x)<sq(v,y));
          trials.right++;
        }
        if(cmp(x,v)<=0 && cmp(y,x)<0) {
          assert.ok(sq(v,x)<sq(v,y));
          trials.left++;
        }
      }
    }
  }
}
console.log(JSON.stringify(trials,null,2));
