import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';

const pins={
  '../verified.json': ['af17ddd2f71d9b19d2ffb2551d54e3a3dfe26591','05246cf359e05361e83038733a059ad99ab2c9c88e89dc3226d04d17323ae122',23822],
  '../../polytope.json': ['147a8b576d5cbc480925b2a558ae83a712ed0213','fe074cc9127f6228ad9d0ebc68a1d7328a1c0e4318b4e79c98a8ebc90da16d07',2972],
  '../../triangulation.json': ['6d0564e4551d907108e911253a353e72c5e126cd','b7d693f549af159b46e2eb4ae6bacf15313b8cc4a99ef73f549b92baa0e8f149',29189],
  '../../symmetry-947/certificate.json': ['cba5446b6e445ae3c72ac09f8dabbfb2d885b7d7','656e0fcc8693a429c266b1fd5cbcd4ebda6b64e285ca610ca8dee5a2eeaadb0d',23904]
};
function read(path){
  const buf=readFileSync(new URL(path,import.meta.url));
  const [git,sha,n]=pins[path];
  assert.equal(buf.length,n);
  assert.equal(createHash('sha256').update(buf).digest('hex'),sha);
  assert.equal(createHash('sha1').update('blob '+n+'\0').update(buf).digest('hex'),git);
  return JSON.parse(buf);
}
function build(centers,poly,tri,weights) {
  const M=1048576n,edges=poly.graphs.find(g=>g.key===poly.target).edges;
  const sum=a=>a.reduce((s,v)=>s+v,0n),sq=x=>x*x;
  const gcd=(a,b)=>b===0n?a:gcd(b,a%b), frac=(a,b)=>{const g=gcd(a,b);return [String(a/g),String(b/g)]};
  const check=(ok,msg)=>{if(!ok)throw Error(msg)};
  return centers.map(c=>{
    const D=BigInt(c.denominator), H=D*M, w=c.capacities.map(BigInt),t=c.half.map(BigInt);
    const p=tri.simplices[c.root].map(i=>poly.vertices[i].map(x=>BigInt(x)*D/BigInt(poly.scale)));
    const beta=weights[c.root].weights.map(BigInt),wt=sum(beta);
    check(beta.every(x=>x>0n)&&sum(w)===D&&sum(t)*2n===D&&t.every((x,i)=>x>=0n&&x<=w[i]),'center');
    check(D%BigInt(poly.scale)===0n&&p.every(v=>sum(v)===D),'vertices');
    check(w.every((x,j)=>x*wt===sum(p.map((v,i)=>v[j]*beta[i]))),'coordinates');
    const h=t.map(()=>0n);let e=0n;
    for(const [i,j] of edges){e+=2n*t[i]*t[j];h[i]+=t[j];h[j]+=t[i]}
    const b=h.reduce((a,v)=>a>v?a:v),margin=sq(D)-25n*e;
    check(margin>0n&&BigInt(c.minimum[0])*sq(D)===e*BigInt(c.minimum[1]),'center energy');
    const old=c.l1Radius.map(BigInt);
    check(old[0]*25n*sq(D)===2n*margin*old[1],'linear radius');
    const marginDen=25n*sq(D);
    const guaranteed=frac(2n*margin*(marginDen+margin),sq(marginDen));
    const rays=p.map(v=>{
      const valid=l=>{
        const lost=sum(t.map((x,i)=>{const a=M*x-(M-l)*w[i]-l*v[i];return a>0n?a:0n}));
        check(2n*lost<=H,'loss');
        const general=lost*(H-lost), local=2n*b*M*lost+sq(lost);
        return 25n*(e*sq(M)+(general<local?general:local))<=sq(H);
      };
      let lo=0n,hi=M+1n;
      while(hi-lo>1n){const mid=(lo+hi)/2n;if(valid(mid))lo=mid;else hi=mid}
      check(lo>0n&&valid(lo)&&(lo===M||!valid(lo+1n)),'dyadic edge');
      const dist=sum(v.map((x,i)=>x>=w[i]?x-w[i]:w[i]-x));
      check(lo*dist*old[1]>M*D*old[0],'strict improvement over old ray');
      return lo;
    });
    const dist=p.map(v=>sum(v.map((x,i)=>x>=w[i]?x-w[i]:w[i]-x)));
    const oldA=old[0]*D,oldB=old[1];
    check(rays.every((l,i)=>5n*l*dist[i]*oldB>7n*M*oldA),'at least 7/5 growth on every ray');
    const detNumer=sum(rays.map((_,i)=>beta[i]*rays.reduce((p,r,j)=>i===j?p:p*r,1n)));
    const oldVolume=frac(oldA**9n*sum(beta.map((x,i)=>x*dist[i])),wt*oldB**9n*dist.reduce((x,d)=>x*d,1n));
    const volRatio=frac(detNumer*BigInt(oldVolume[1]),wt*M**9n*BigInt(oldVolume[0]));
    check(BigInt(volRatio[0])>1000n*BigInt(volRatio[1]),'1000-fold increase over old ray-cut simplex');
    return {root:c.root,rayNumerators:rays.map(Number),denominator:Number(M),
      radiusImproved:guaranteed, oldRaySimplexVolumeFactor:volRatio, relativeSimplexVolume:frac(detNumer,wt*M**9n)};
  });
}
const result=build(read('../verified.json'),read('../../polytope.json'),read('../../triangulation.json'),read('../../symmetry-947/certificate.json').witnesses);
assert.deepEqual(result,JSON.parse(readFileSync(new URL('rays.json',import.meta.url))));
console.log(JSON.stringify({centers:result.length,rays:result.reduce((s,x)=>s+x.rayNumerators.length,0),denominator:result[0].denominator}));
