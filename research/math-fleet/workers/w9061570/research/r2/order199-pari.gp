default(parisizemax, 512000000);
N = (10^199 - 1) / (9*797*29453*2253079);
if(type(N) != "t_INT", error("nonintegral cofactor"));
C = primecert(N);
if(!primecertisvalid(C), error("certificate failed"));
write("order199-primecert.txt", C);
print("PARI validated the order-199 factor");
quit(0);
