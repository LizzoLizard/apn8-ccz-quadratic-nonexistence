/* Orbit sizes of the 4 ORB_M4 tensors under G = {(A,Cw,B)}: A in GL(U1), Cw in GL(W1) preserving the
   normalized A1 (A1(Cw u)(Ax,Az) = A1(u)(x,z)), B in GL(U2). Action: c'(u,x) = B^T c(Cw u, A x). */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
static const uint16_t ORB_M4[4][4] = {{4105,18,8352,19456},{4105,18,8612,19456},{4105,18,8928,19456},{18,12717,4681,19456}};
static unsigned A1x(unsigned r, unsigned x){ unsigned x0=x&1,x1=(x>>1)&1,x2=(x>>2)&1; switch(r){case 0: return (x2<<1)|(x1<<2); case 1: return x2|(x0<<2); case 2: return x1|(x0<<1); default: return 0;} }
static unsigned A1ux(unsigned u, unsigned x){ unsigned a=0; for(int r=0;r<4;r++) if((u>>r)&1) a^=A1x(r,x); return a; }
static unsigned form(unsigned u, unsigned x, unsigned z){ return __builtin_parity(A1ux(u,x)&z); }
static unsigned mv(const uint8_t c[4], unsigned v){ unsigned o=0; for(int i=0;i<4;i++) if((v>>i)&1) o^=c[i]; return o; }
static uint8_t GL[20160][4]; static int nGL=0;
static void build_gl(void){ for(unsigned m=0;m<65536;m++){ uint8_t c[4]={m&15,(m>>4)&15,(m>>8)&15,(m>>12)&15}; unsigned sp=1; int ok=1; for(int i=0;i<4&&ok;i++){ if((sp>>c[i])&1){ok=0;break;} unsigned ns=sp; for(unsigned v=0;v<16;v++) if((sp>>v)&1) ns|=1u<<(v^c[i]); sp=ns;} if(ok) memcpy(GL[nGL++],c,4);} }
/* tensor as T[u][x] full table (u,x in 0..15) of 4-bit values */
static void table_from_orb(const uint16_t M[4], uint8_t T[16][16]){ for(unsigned u=0;u<16;u++) for(unsigned x=0;x<16;x++){ unsigned v=0; for(int j=0;j<4;j++){ int s=0; for(int r=0;r<4;r++) if((u>>r)&1) for(int i=0;i<4;i++) if((x>>i)&1) s^=(M[j]>>(4*r+i))&1; v|=(unsigned)s<<j; } T[u][x]=v; } }
static unsigned BT(const uint8_t B[4], unsigned w){ /* (B^T w): component k = parity(w & B e_k) */ unsigned o=0; for(int k=0;k<4;k++) o|=(unsigned)__builtin_parity(w & B[k])<<k; return o; }
/* validity (L0+L1 on W1 side) */
static int valid(uint8_t T[16][16]){ unsigned seen=0; for(unsigned x=1;x<16;x++){ int b=0; for(unsigned u=1;u<16;u++) if(A1ux(u,x)==0 && T[u][x]==0){ if(b) return 0; b=u; } if(!b||((seen>>b)&1)) return 0; seen|=1u<<b; } return 1; }
static int H_A[200000], H_C[200000]; static int nH=0;
int main(void){
  build_gl();
  for(int a=0;a<nGL;a++) for(int c=0;c<nGL;c++){
    const uint8_t *A=GL[a], *C=GL[c]; int ok=1;
    for(int r=0;r<4&&ok;r++) for(int i=0;i<4&&ok;i++) for(int k=i+1;k<4&&ok;k++)
      if(form(C[r],A[i],A[k])!=form(1u<<r,1u<<i,1u<<k)) ok=0;
    if(ok){ H_A[nH]=a; H_C[nH]=c; nH++; }
  }
  printf("|H| (A,Cw pairs preserving A1) = %d ; |G| = %lld\n", nH, (long long)nH*nGL);
  uint8_t T[4][16][16]; for(int t=0;t<4;t++){ table_from_orb(ORB_M4[t],T[t]); printf("rep %d valid=%d\n",t,valid(T[t])); }
  long long sum=0;
  /* for each (A,Cw) compute pulled-back table P(u,x)=c(Cw u, A x); then B with B^T P = target */
  long long hit[4][4]={{0}};
  for(int h=0;h<nH;h++){ const uint8_t *A=GL[H_A[h]], *C=GL[H_C[h]];
    for(int s=0;s<4;s++){ uint8_t P[16][16]; for(unsigned u=0;u<16;u++) for(unsigned x=0;x<16;x++) P[u][x]=T[s][mv(C,u)][mv(A,x)];
      for(int b=0;b<nGL;b++){ const uint8_t *B=GL[b];
        for(int t=0;t<4;t++){ int eq=1; for(unsigned u=1;u<16&&eq;u<<=1) for(unsigned x=1;x<16&&eq;x<<=1) if(BT(B,P[u][x])!=T[t][u][x]) eq=0; if(eq) hit[s][t]++; } } } }
  for(int s=0;s<4;s++){ printf("rep %d: |Stab|=%lld orbit=%lld ; maps to reps:",s,hit[s][s],(long long)nH*nGL/hit[s][s]); for(int t=0;t<4;t++) printf(" %lld",hit[s][t]); printf("\n"); sum+=(long long)nH*nGL/hit[s][s]; }
  printf("SUM of 4 orbit sizes = %lld\n",sum);
  return 0;
}
