import {stripeMasks} from "../n48-28-196/stripe_masks.mjs";

export function fixedStripeGate(width,height,labels) {
 if(width%2||height%2)throw Error("The board must have even dimensions");
 const index=new Map(labels.map((k,i)=>[k,1n<<BigInt(i)])), check=stripeMasks(labels);
 return (remaining,y,schedule)=>{
  let oddWidth=0n,rows=0;
  for(const [k,start,w,h] of schedule) {
   if(w%2)oddWidth|=index.get(k);
   else rows+=(start%2?-1:1)*w/2;
  }
  return check(BigInt(remaining),oddWidth,rows);
 };
}
