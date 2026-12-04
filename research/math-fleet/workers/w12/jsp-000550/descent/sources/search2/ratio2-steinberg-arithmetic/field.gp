default(realprecision,115);
fi=x^6+10*x^4-10*x^3+4*x+10;
fo=x^6-2*x^5-165*x^4+10*x^3+1955*x^2+732*x-7659;
raw=polcompositum(fi,fo,1)[1];rr=polredbest(raw[1],1);nf=nfinit(rr[1]);
if(nf.disc!=137866897975685460138806651501894805722581286784099942400000000000000000000000000000000000000,error("degree-36 discriminant"));
