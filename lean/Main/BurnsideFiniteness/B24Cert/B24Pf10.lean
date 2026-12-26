import CoreGroup
import Exp4
import Exp4TCCore
import B24Defs4
import B24Pf9

namespace BurnsideFiniteness.B24
set_option autoImplicit false
universe u
variable {G : Type u} [Exp4Group G] (a b : G)

theorem p32899 : (c1438 a b) * TCGen.eval a b TCGen.A = (c7424 a b) := rfl
theorem p32900 : (c7424 a b) * TCGen.eval a b TCGen.a = (c1438 a b) := tc_inv a b (p32899 a b)
theorem p32901 : (c7424 a b) * TCGen.eval a b TCGen.b = (c7425 a b) := rfl
theorem p32902 : (c7425 a b) * TCGen.eval a b TCGen.B = (c7424 a b) := tc_inv a b (p32901 a b)
theorem p32903 : (c7425 a b) * TCGen.eval a b TCGen.a = (c7426 a b) := rfl
theorem p32905 : (c7426 a b) * TCGen.eval a b TCGen.b = (c5342 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c289 a b)) (p768 a b)) (p770 a b)) (p32740 a b)) (p32895 a b)) (p4312 a b)) (p4314 a b)) (p32899 a b)) (p32901 a b)) (p32903 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c289 a b)) (p834 a b)) (p5610 a b)) (p5608 a b)) (p5606 a b)) (p20478 a b)) (p20480 a b)) rfl
theorem p32907 : (c7419 a b) * TCGen.eval a b TCGen.B = (c7427 a b) := rfl
theorem p32909 : (c7427 a b) * TCGen.eval a b TCGen.a = (c7428 a b) := rfl
theorem p32910 : (c7428 a b) * TCGen.eval a b TCGen.A = (c7427 a b) := tc_inv a b (p32909 a b)
theorem p32911 : (c7428 a b) * TCGen.eval a b TCGen.b = (c7429 a b) := rfl
theorem p32913 : (c7429 a b) * TCGen.eval a b TCGen.A = (c7430 a b) := rfl
theorem p32915 : (c7430 a b) * TCGen.eval a b TCGen.B = (c7431 a b) := rfl
theorem p32917 : (c7431 a b) * TCGen.eval a b TCGen.a = (c7432 a b) := rfl
theorem p32919 : (c7432 a b) * TCGen.eval a b TCGen.b = (c6036 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c289 a b)) (p768 a b)) (p770 a b)) (p32740 a b)) (p32907 a b)) (p32909 a b)) (p32911 a b)) (p32913 a b)) (p32915 a b)) (p32917 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c289 a b)) (p767 a b)) (p131 a b)) (p8732 a b)) (p8865 a b)) (p9208 a b)) (p24188 a b)) rfl
theorem p32921 : (c293 a b) * TCGen.eval a b TCGen.B = (c7433 a b) := rfl
theorem p32922 : (c7433 a b) * TCGen.eval a b TCGen.b = (c293 a b) := tc_inv a b (p32921 a b)
theorem p32923 : (c7433 a b) * TCGen.eval a b TCGen.B = (c7434 a b) := rfl
theorem p32925 : (c7434 a b) * TCGen.eval a b TCGen.a = (c7435 a b) := rfl
theorem p32927 : (c7435 a b) * TCGen.eval a b TCGen.B = (c2698 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c289 a b)) (p768 a b)) (p8795 a b)) (p8908 a b)) (p8906 a b)) (p772 a b)) (p774 a b)) (p32921 a b)) (p32923 a b)) (p32925 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c289 a b)) (p767 a b)) (p444 a b)) (p5307 a b)) (p8807 a b)) (p8972 a b)) (p8970 a b)) rfl
theorem p32929 : (c292 a b) * TCGen.eval a b TCGen.a = (c7436 a b) := rfl
theorem p32930 : (c7436 a b) * TCGen.eval a b TCGen.A = (c292 a b) := tc_inv a b (p32929 a b)
theorem p32932 : (c5512 a b) * TCGen.eval a b TCGen.a = (c7437 a b) := rfl
theorem p32933 : (c7437 a b) * TCGen.eval a b TCGen.A = (c5512 a b) := tc_inv a b (p32932 a b)
theorem p32934 : (c7437 a b) * TCGen.eval a b TCGen.B = (c7423 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c290 a b)) (p29006 a b)) (p8849 a b)) (p8851 a b)) (p18083 a b)) (p29070 a b)) (p18114 a b)) (p21565 a b)) (p32932 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c290 a b)) (p770 a b)) (p32740 a b)) (p32892 a b)) rfl
theorem p32935 : (c7423 a b) * TCGen.eval a b TCGen.b = (c7437 a b) := tc_inv a b (p32934 a b)
theorem p32936 : (c4097 a b) * TCGen.eval a b TCGen.b = (c7438 a b) := rfl
theorem p32938 : (c7438 a b) * TCGen.eval a b TCGen.b = (c7439 a b) := rfl
theorem p32939 : (c7439 a b) * TCGen.eval a b TCGen.B = (c7438 a b) := tc_inv a b (p32938 a b)
theorem p32940 : (c7439 a b) * TCGen.eval a b TCGen.a = (c7440 a b) := rfl
theorem p32941 : (c7440 a b) * TCGen.eval a b TCGen.A = (c7439 a b) := tc_inv a b (p32940 a b)
theorem p32942 : (c7440 a b) * TCGen.eval a b TCGen.b = (c7441 a b) := rfl
theorem p32943 : (c7441 a b) * TCGen.eval a b TCGen.B = (c7440 a b) := tc_inv a b (p32942 a b)
theorem p32944 : (c7441 a b) * TCGen.eval a b TCGen.b = (c6264 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c290 a b)) (p29006 a b)) (p20020 a b)) (p23578 a b)) (p13979 a b)) (p32936 a b)) (p32938 a b)) (p32940 a b)) (p32942 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c290 a b)) (p8795 a b)) (p8908 a b)) (p24818 a b)) rfl
theorem p32945 : (c6264 a b) * TCGen.eval a b TCGen.B = (c7441 a b) := tc_inv a b (p32944 a b)
theorem p32946 : (c4604 a b) * TCGen.eval a b TCGen.B = (c7442 a b) := rfl
theorem p32947 : (c7442 a b) * TCGen.eval a b TCGen.b = (c4604 a b) := tc_inv a b (p32946 a b)
theorem p32948 : (c7442 a b) * TCGen.eval a b TCGen.a = (c7443 a b) := rfl
theorem p32949 : (c7443 a b) * TCGen.eval a b TCGen.A = (c7442 a b) := tc_inv a b (p32948 a b)
theorem p32950 : (c7443 a b) * TCGen.eval a b TCGen.B = (c6263 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c290 a b)) (p29006 a b)) (p18384 a b)) (p8341 a b)) (p13979 a b)) (p23580 a b)) (p32946 a b)) (p32948 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c290 a b)) (p770 a b)) (p8905 a b)) (p24818 a b)) (p24816 a b)) rfl
theorem p32951 : (c6263 a b) * TCGen.eval a b TCGen.b = (c7443 a b) := tc_inv a b (p32950 a b)
theorem p32952 : (c5884 a b) * TCGen.eval a b TCGen.a = (c7444 a b) := rfl
theorem p32953 : (c7444 a b) * TCGen.eval a b TCGen.A = (c5884 a b) := tc_inv a b (p32952 a b)
theorem p32954 : (c7444 a b) * TCGen.eval a b TCGen.a = (c7445 a b) := rfl
theorem p32955 : (c7445 a b) * TCGen.eval a b TCGen.A = (c7444 a b) := tc_inv a b (p32954 a b)
theorem p32956 : (c7445 a b) * TCGen.eval a b TCGen.B = (c7446 a b) := rfl
theorem p32957 : (c7446 a b) * TCGen.eval a b TCGen.b = (c7445 a b) := tc_inv a b (p32956 a b)
theorem p32958 : (c7446 a b) * TCGen.eval a b TCGen.a = (c7423 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c290 a b)) (p29006 a b)) (p8849 a b)) (p1004 a b)) (p834 a b)) (p5610 a b)) (p17951 a b)) (p32755 a b)) (p8962 a b)) (p23496 a b)) (p32952 a b)) (p32954 a b)) (p32956 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c290 a b)) (p770 a b)) (p32740 a b)) (p32892 a b)) rfl
theorem p32959 : (c7423 a b) * TCGen.eval a b TCGen.A = (c7446 a b) := tc_inv a b (p32958 a b)
theorem p32960 : (c6195 a b) * TCGen.eval a b TCGen.b = (c7447 a b) := rfl
theorem p32961 : (c7447 a b) * TCGen.eval a b TCGen.B = (c6195 a b) := tc_inv a b (p32960 a b)
theorem p32962 : (c7447 a b) * TCGen.eval a b TCGen.a = (c6264 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c290 a b)) (p29006 a b)) (p8849 a b)) (p1003 a b)) (p11305 a b)) (p18018 a b)) (p7048 a b)) (p6371 a b)) (p6347 a b)) (p6358 a b)) (p11985 a b)) (p24619 a b)) (p32960 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c290 a b)) (p8795 a b)) (p8908 a b)) (p24818 a b)) rfl
theorem p32963 : (c6264 a b) * TCGen.eval a b TCGen.A = (c7447 a b) := tc_inv a b (p32962 a b)
theorem p32964 : (c5931 a b) * TCGen.eval a b TCGen.a = (c6002 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c290 a b)) (p29006 a b)) (p8849 a b)) (p8851 a b)) (p3216 a b)) (p3217 a b)) (p18083 a b)) (p23834 a b)) (p23832 a b)) (p23831 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c290 a b)) (p29006 a b)) (p20020 a b)) (p29089 a b)) (p17071 a b)) (p17070 a b)) (p29094 a b)) rfl
theorem p32966 : (c4223 a b) * TCGen.eval a b TCGen.B = (c7447 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c290 a b)) (p29006 a b)) (p8849 a b)) (p8851 a b)) (p3215 a b)) (p18018 a b)) (p7048 a b)) (p6756 a b)) (p7488 a b)) (p6358 a b)) (p11985 a b)) (p14449 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c290 a b)) (p770 a b)) (p8905 a b)) (p24818 a b)) (p32963 a b)) rfl
theorem p32967 : (c7447 a b) * TCGen.eval a b TCGen.b = (c4223 a b) := tc_inv a b (p32966 a b)
theorem p32968 : (c4101 a b) * TCGen.eval a b TCGen.B = (c7448 a b) := rfl
theorem p32969 : (c7448 a b) * TCGen.eval a b TCGen.b = (c4101 a b) := tc_inv a b (p32968 a b)
theorem p32970 : (c7448 a b) * TCGen.eval a b TCGen.a = (c7449 a b) := rfl
theorem p32972 : (c7449 a b) * TCGen.eval a b TCGen.b = (c7450 a b) := rfl
theorem p32973 : (c7450 a b) * TCGen.eval a b TCGen.B = (c7449 a b) := tc_inv a b (p32972 a b)
theorem p32974 : (c7450 a b) * TCGen.eval a b TCGen.a = (c7451 a b) := rfl
theorem p32975 : (c7451 a b) * TCGen.eval a b TCGen.A = (c7450 a b) := tc_inv a b (p32974 a b)
theorem p32976 : (c7451 a b) * TCGen.eval a b TCGen.B = (c7452 a b) := rfl
theorem p32977 : (c7452 a b) * TCGen.eval a b TCGen.b = (c7451 a b) := tc_inv a b (p32976 a b)
theorem p32978 : (c7452 a b) * TCGen.eval a b TCGen.a = (c7427 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c290 a b)) (p29006 a b)) (p20020 a b)) (p20013 a b)) (p5694 a b)) (p1098 a b)) (p5673 a b)) (p13991 a b)) (p32968 a b)) (p32970 a b)) (p32972 a b)) (p32974 a b)) (p32976 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c290 a b)) (p770 a b)) (p32740 a b)) (p32907 a b)) rfl
theorem p32979 : (c7427 a b) * TCGen.eval a b TCGen.A = (c7452 a b) := tc_inv a b (p32978 a b)
theorem p32980 : (c5204 a b) * TCGen.eval a b TCGen.a = (c7453 a b) := rfl
theorem p32982 : (c7453 a b) * TCGen.eval a b TCGen.b = (c7454 a b) := rfl
theorem p32984 : (c7454 a b) * TCGen.eval a b TCGen.A = (c7455 a b) := rfl
theorem p32986 : (c7455 a b) * TCGen.eval a b TCGen.B = (c7456 a b) := rfl
theorem p32988 : (c7456 a b) * TCGen.eval a b TCGen.a = (c7457 a b) := rfl
theorem p32990 : (c7457 a b) * TCGen.eval a b TCGen.b = (c7458 a b) := rfl
theorem p32992 : (c7458 a b) * TCGen.eval a b TCGen.A = (c7459 a b) := rfl
theorem p32993 : (c7459 a b) * TCGen.eval a b TCGen.a = (c7458 a b) := tc_inv a b (p32992 a b)
theorem p32994 : (c7459 a b) * TCGen.eval a b TCGen.B = (c7460 a b) := rfl
theorem p32995 : (c7460 a b) * TCGen.eval a b TCGen.b = (c7459 a b) := tc_inv a b (p32994 a b)
theorem p32996 : (c7460 a b) * TCGen.eval a b TCGen.a = (c293 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c290 a b)) (p29006 a b)) (p20020 a b)) (p29089 a b)) (p29097 a b)) (p32980 a b)) (p32982 a b)) (p32984 a b)) (p32986 a b)) (p32988 a b)) (p32990 a b)) (p32992 a b)) (p32994 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c290 a b)) (p770 a b)) (p772 a b)) (p774 a b)) rfl
theorem p32997 : (c293 a b) * TCGen.eval a b TCGen.A = (c7460 a b) := tc_inv a b (p32996 a b)
theorem p32998 : (c1435 a b) * TCGen.eval a b TCGen.b = (c7427 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c290 a b)) (p29006 a b)) (p20020 a b)) (p23578 a b)) (p8340 a b)) (p29041 a b)) (p9564 a b)) (p3188 a b)) (p9750 a b)) (p21512 a b)) (p4311 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c290 a b)) (p8795 a b)) (p8908 a b)) (p8906 a b)) (p32740 a b)) (p32907 a b)) rfl
theorem p32999 : (c7427 a b) * TCGen.eval a b TCGen.B = (c1435 a b) := tc_inv a b (p32998 a b)
theorem p33000 : (c7436 a b) * TCGen.eval a b TCGen.a = (c7419 a b) := tc_ded a b [TCGen.a, TCGen.a] [TCGen.A] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_nil a b (c291 a b)) (p772 a b)) (p32929 a b)) (path_step a b (path_nil a b (c291 a b)) (p32740 a b)) rfl
theorem p33001 : (c7436 a b) = (c7423 a b) := tc_col_i a b (p33000 a b) (p32892 a b) rfl
theorem p33002 : (c7423 a b) = (c7436 a b) := tc_sym (p33001 a b)
theorem p33003 : (c7436 a b) = (c7423 a b) := tc_sym (p33002 a b)
theorem p33004 : (c7423 a b) = (c7436 a b) := tc_sym (p33003 a b)
theorem p33005 : (c7446 a b) = (c292 a b) := tc_col a b (p33004 a b) (p32959 a b) (p32930 a b)
theorem p33006 : (c292 a b) = (c7446 a b) := tc_sym (p33005 a b)
theorem p33007 : (c7446 a b) = (c292 a b) := tc_sym (p33006 a b)
theorem p33008 : (c292 a b) = (c7446 a b) := tc_sym (p33007 a b)
theorem p33009 : (c292 a b) * TCGen.eval a b TCGen.a = (c7423 a b) := tc_cong a b (p33008 a b) (p32958 a b) rfl
theorem p33010 : (c7423 a b) * TCGen.eval a b TCGen.A = (c292 a b) := tc_inv a b (p33009 a b)
theorem p33011 : (c292 a b) = (c7446 a b) := tc_sym (p33007 a b)
theorem p33012 : (c3515 a b) = (c7445 a b) := tc_col a b (p33011 a b) (p32732 a b) (p32957 a b)
theorem p33013 : (c7445 a b) = (c3515 a b) := tc_sym (p33012 a b)
theorem p33014 : (c3515 a b) = (c7445 a b) := tc_sym (p33013 a b)
theorem p33015 : (c3515 a b) * TCGen.eval a b TCGen.A = (c7444 a b) := tc_cong a b (p33014 a b) (p32955 a b) rfl
theorem p33016 : (c7444 a b) * TCGen.eval a b TCGen.a = (c3515 a b) := tc_inv a b (p33015 a b)
theorem p33017 : (c294 a b) * TCGen.eval a b TCGen.B = (c6262 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p772 a b)) (p774 a b)) (p776 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p8905 a b)) (p24818 a b)) (p24816 a b)) (p24814 a b)) rfl
theorem p33018 : (c6262 a b) * TCGen.eval a b TCGen.b = (c294 a b) := tc_inv a b (p33017 a b)
theorem p33019 : (c7437 a b) * TCGen.eval a b TCGen.a = (c3471 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p772 a b)) (p33009 a b)) (p32935 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p771 a b)) (p769 a b)) (p1005 a b)) (p8851 a b)) (p3216 a b)) (p18109 a b)) (p18114 a b)) (p11196 a b)) rfl
theorem p33021 : (c7423 a b) * TCGen.eval a b TCGen.B = (c7461 a b) := rfl
theorem p33023 : (c7461 a b) * TCGen.eval a b TCGen.a = (c7462 a b) := rfl
theorem p33025 : (c7462 a b) * TCGen.eval a b TCGen.a = (c7463 a b) := rfl
theorem p33027 : (c7463 a b) * TCGen.eval a b TCGen.B = (c6206 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p772 a b)) (p33009 a b)) (p33021 a b)) (p33023 a b)) (p33025 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p8905 a b)) (p24818 a b)) (p32963 a b)) (p32967 a b)) (p24653 a b)) (p24650 a b)) rfl
theorem p33029 : (c3514 a b) * TCGen.eval a b TCGen.b = (c293 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p772 a b)) (p32732 a b)) (p33015 a b)) (p33016 a b)) (p11396 a b)) (p11394 a b)) (p11393 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p772 a b)) (p774 a b)) (p32997 a b)) (p32996 a b)) rfl
theorem p33030 : (c3514 a b) = (c7433 a b) := tc_col_i a b (p33029 a b) (p32921 a b) rfl
theorem p33031 : (c7433 a b) = (c3514 a b) := tc_sym (p33030 a b)
theorem p33032 : (c3514 a b) = (c7433 a b) := tc_sym (p33031 a b)
theorem p33033 : (c3514 a b) * TCGen.eval a b TCGen.b = (c293 a b) := tc_cong a b (p33032 a b) (p32922 a b) rfl
theorem p33034 : (c293 a b) * TCGen.eval a b TCGen.B = (c3514 a b) := tc_inv a b (p33033 a b)
theorem p33035 : (c3514 a b) = (c7433 a b) := tc_sym (p33031 a b)
theorem p33036 : (c3515 a b) = (c7434 a b) := tc_col a b (p33035 a b) (p11395 a b) (p32923 a b)
theorem p33037 : (c7434 a b) = (c3515 a b) := tc_sym (p33036 a b)
theorem p33038 : (c3515 a b) = (c7434 a b) := tc_sym (p33037 a b)
theorem p33039 : (c2695 a b) = (c7435 a b) := tc_col a b (p33038 a b) (p11397 a b) (p32925 a b)
theorem p33040 : (c7435 a b) = (c2695 a b) := tc_sym (p33039 a b)
theorem p33041 : (c2695 a b) = (c7435 a b) := tc_sym (p33040 a b)
theorem p33042 : (c2694 a b) = (c2698 a b) := tc_col a b (p33041 a b) (p8960 a b) (p32927 a b)
theorem p33043 : (c2698 a b) = (c2694 a b) := tc_sym (p33042 a b)
theorem p33044 : (c2694 a b) = (c2698 a b) := tc_sym (p33043 a b)
theorem p33045 : (c2693 a b) = (c2697 a b) := tc_col a b (p33044 a b) (p8958 a b) (p8968 a b)
theorem p33046 : (c2697 a b) = (c2693 a b) := tc_sym (p33045 a b)
theorem p33047 : (c2694 a b) = (c2698 a b) := tc_sym (p33043 a b)
theorem p33048 : (c5848 a b) = (c2699 a b) := tc_col a b (p33047 a b) (p23383 a b) (p8969 a b)
theorem p33049 : (c2699 a b) = (c5848 a b) := tc_sym (p33048 a b)
theorem p33050 : (c5848 a b) = (c2699 a b) := tc_sym (p33049 a b)
theorem p33051 : (c2693 a b) = (c2697 a b) := tc_sym (p33046 a b)
theorem p33052 : (c2693 a b) * TCGen.eval a b TCGen.b = (c2696 a b) := tc_cong a b (p33051 a b) (p8966 a b) rfl
theorem p33053 : (c2696 a b) * TCGen.eval a b TCGen.B = (c2693 a b) := tc_inv a b (p33052 a b)
theorem p33054 : (c2699 a b) = (c5848 a b) := tc_sym (p33050 a b)
theorem p33055 : (c1715 a b) = (c5847 a b) := tc_col a b (p33054 a b) (p23337 a b) (p23381 a b)
theorem p33056 : (c5847 a b) = (c1715 a b) := tc_sym (p33055 a b)
theorem p33057 : (c2699 a b) = (c5848 a b) := tc_sym (p33050 a b)
theorem p33058 : (c2699 a b) * TCGen.eval a b TCGen.b = (c2694 a b) := tc_cong a b (p33057 a b) (p23382 a b) rfl
theorem p33059 : (c2694 a b) * TCGen.eval a b TCGen.B = (c2699 a b) := tc_inv a b (p33058 a b)
theorem p33060 : (c1715 a b) = (c5847 a b) := tc_sym (p33056 a b)
theorem p33061 : (c1716 a b) = (c1712 a b) := tc_col a b (p33060 a b) (p5332 a b) (p23379 a b)
theorem p33062 : (c1712 a b) = (c1716 a b) := tc_sym (p33061 a b)
theorem p33063 : (c1716 a b) = (c1712 a b) := tc_sym (p33062 a b)
theorem p33064 : (c1712 a b) = (c1716 a b) := tc_sym (p33063 a b)
theorem p33065 : (c1713 a b) = (c1717 a b) := tc_col a b (p33064 a b) (p5324 a b) (p5334 a b)
theorem p33066 : (c1717 a b) = (c1713 a b) := tc_sym (p33065 a b)
theorem p33067 : (c1712 a b) = (c1716 a b) := tc_sym (p33063 a b)
theorem p33068 : (c1712 a b) * TCGen.eval a b TCGen.b = (c1715 a b) := tc_cong a b (p33067 a b) (p5333 a b) rfl
theorem p33069 : (c1715 a b) * TCGen.eval a b TCGen.B = (c1712 a b) := tc_inv a b (p33068 a b)
theorem p33070 : (c1713 a b) = (c1717 a b) := tc_sym (p33066 a b)
theorem p33071 : (c1714 a b) = (c1817 a b) := tc_col a b (p33070 a b) (p5326 a b) (p5618 a b)
theorem p33072 : (c1817 a b) = (c1714 a b) := tc_sym (p33071 a b)
theorem p33073 : (c1713 a b) = (c1717 a b) := tc_sym (p33066 a b)
theorem p33074 : (c1713 a b) * TCGen.eval a b TCGen.B = (c1718 a b) := tc_cong a b (p33073 a b) (p5336 a b) rfl
theorem p33075 : (c1718 a b) * TCGen.eval a b TCGen.b = (c1713 a b) := tc_inv a b (p33074 a b)
theorem p33076 : (c1714 a b) = (c1817 a b) := tc_sym (p33072 a b)
theorem p33077 : (c1766 a b) = (c1816 a b) := tc_col a b (p33076 a b) (p5466 a b) (p5616 a b)
theorem p33078 : (c1816 a b) = (c1766 a b) := tc_sym (p33077 a b)
theorem p33079 : (c1766 a b) = (c1816 a b) := tc_sym (p33078 a b)
theorem p33080 : (c1819 a b) = (c1815 a b) := tc_col a b (p33079 a b) (p5622 a b) (p5614 a b)
theorem p33081 : (c1815 a b) = (c1819 a b) := tc_sym (p33080 a b)
theorem p33082 : (c1819 a b) = (c1815 a b) := tc_sym (p33081 a b)
theorem p33083 : (c1815 a b) = (c1819 a b) := tc_sym (p33082 a b)
theorem p33084 : (c1815 a b) * TCGen.eval a b TCGen.B = (c1766 a b) := tc_cong a b (p33083 a b) (p5623 a b) rfl
theorem p33085 : (c1766 a b) * TCGen.eval a b TCGen.b = (c1815 a b) := tc_inv a b (p33084 a b)
theorem p33086 : (c3514 a b) * TCGen.eval a b TCGen.a = (c7464 a b) := rfl
theorem p33087 : (c7464 a b) * TCGen.eval a b TCGen.A = (c3514 a b) := tc_inv a b (p33086 a b)
theorem p33088 : (c7464 a b) * TCGen.eval a b TCGen.b = (c7465 a b) := rfl
theorem p33090 : (c7465 a b) * TCGen.eval a b TCGen.b = (c7466 a b) := rfl
theorem p33092 : (c7466 a b) * TCGen.eval a b TCGen.a = (c1832 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p772 a b)) (p32732 a b)) (p11396 a b)) (p33086 a b)) (p33088 a b)) (p33090 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p771 a b)) (p8795 a b)) (p28989 a b)) (p5700 a b)) (p10411 a b)) rfl
theorem p33093 : (c1832 a b) * TCGen.eval a b TCGen.A = (c7466 a b) := tc_inv a b (p33092 a b)
theorem p33094 : (c7464 a b) * TCGen.eval a b TCGen.B = (c7467 a b) := rfl
theorem p33096 : (c7467 a b) * TCGen.eval a b TCGen.B = (c7466 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p772 a b)) (p774 a b)) (p33034 a b)) (p33086 a b)) (p33094 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p8905 a b)) (p8907 a b)) (p28989 a b)) (p5701 a b)) (p5710 a b)) (p33093 a b)) rfl
theorem p33098 : (c1437 a b) * TCGen.eval a b TCGen.a = (c1540 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p772 a b)) (p33009 a b)) (p32893 a b)) (p32895 a b)) (p4312 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p771 a b)) (p769 a b)) (p1005 a b)) (p8848 a b)) (p18384 a b)) (p18380 a b)) (p1467 a b)) (p4709 a b)) (p4707 a b)) (p4705 a b)) rfl
theorem p33099 : (c1540 a b) * TCGen.eval a b TCGen.A = (c1437 a b) := tc_inv a b (p33098 a b)
theorem p33100 : (c7428 a b) * TCGen.eval a b TCGen.a = (c7468 a b) := rfl
theorem p33102 : (c7468 a b) * TCGen.eval a b TCGen.a = (c7469 a b) := rfl
theorem p33104 : (c7469 a b) * TCGen.eval a b TCGen.B = (c7470 a b) := rfl
theorem p33105 : (c7470 a b) * TCGen.eval a b TCGen.b = (c7469 a b) := tc_inv a b (p33104 a b)
theorem p33106 : (c7470 a b) * TCGen.eval a b TCGen.a = (c7471 a b) := rfl
theorem p33107 : (c7471 a b) * TCGen.eval a b TCGen.A = (c7470 a b) := tc_inv a b (p33106 a b)
theorem p33108 : (c7471 a b) * TCGen.eval a b TCGen.a = (c7472 a b) := rfl
theorem p33109 : (c7472 a b) * TCGen.eval a b TCGen.A = (c7471 a b) := tc_inv a b (p33108 a b)
theorem p33110 : (c7472 a b) * TCGen.eval a b TCGen.a = (c7473 a b) := rfl
theorem p33111 : (c7473 a b) * TCGen.eval a b TCGen.A = (c7472 a b) := tc_inv a b (p33110 a b)
theorem p33112 : (c7473 a b) * TCGen.eval a b TCGen.B = (c7474 a b) := rfl
theorem p33113 : (c7474 a b) * TCGen.eval a b TCGen.b = (c7473 a b) := tc_inv a b (p33112 a b)
theorem p33114 : (c7474 a b) * TCGen.eval a b TCGen.a = (c7447 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p772 a b)) (p33009 a b)) (p32893 a b)) (p32907 a b)) (p32909 a b)) (p33100 a b)) (p33102 a b)) (p33104 a b)) (p33106 a b)) (p33108 a b)) (p33110 a b)) (p33112 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p8905 a b)) (p24818 a b)) (p32963 a b)) rfl
theorem p33115 : (c7447 a b) * TCGen.eval a b TCGen.A = (c7474 a b) := tc_inv a b (p33114 a b)
theorem p33116 : (c3470 a b) * TCGen.eval a b TCGen.a = (c7475 a b) := rfl
theorem p33117 : (c7475 a b) * TCGen.eval a b TCGen.A = (c3470 a b) := tc_inv a b (p33116 a b)
theorem p33118 : (c7475 a b) * TCGen.eval a b TCGen.b = (c7476 a b) := rfl
theorem p33119 : (c7476 a b) * TCGen.eval a b TCGen.B = (c7475 a b) := tc_inv a b (p33118 a b)
theorem p33120 : (c7476 a b) * TCGen.eval a b TCGen.A = (c7477 a b) := rfl
theorem p33121 : (c7477 a b) * TCGen.eval a b TCGen.a = (c7476 a b) := tc_inv a b (p33120 a b)
theorem p33122 : (c7477 a b) * TCGen.eval a b TCGen.a = (c7460 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p772 a b)) (p33009 a b)) (p32935 a b)) (p32933 a b)) (p32932 a b)) (p33019 a b)) (p11194 a b)) (p11192 a b)) (p11191 a b)) (p33116 a b)) (p33118 a b)) (p33120 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p772 a b)) (p774 a b)) (p32997 a b)) rfl
theorem p33123 : (c7476 a b) = (c7460 a b) := tc_col a b rfl (p33121 a b) (p33122 a b)
theorem p33124 : (c7460 a b) = (c7476 a b) := tc_sym (p33123 a b)
theorem p33125 : (c7476 a b) = (c7460 a b) := tc_sym (p33124 a b)
theorem p33126 : (c7460 a b) = (c7476 a b) := tc_sym (p33125 a b)
theorem p33127 : (c7460 a b) * TCGen.eval a b TCGen.A = (c7477 a b) := tc_cong a b (p33126 a b) (p33120 a b) rfl
theorem p33128 : (c7477 a b) * TCGen.eval a b TCGen.a = (c7460 a b) := tc_inv a b (p33127 a b)
theorem p33129 : (c7460 a b) = (c7476 a b) := tc_sym (p33125 a b)
theorem p33130 : (c7460 a b) * TCGen.eval a b TCGen.B = (c7475 a b) := tc_cong a b (p33129 a b) (p33119 a b) rfl
theorem p33132 : (c7437 a b) * TCGen.eval a b TCGen.b = (c7478 a b) := rfl
theorem p33133 : (c7478 a b) * TCGen.eval a b TCGen.B = (c7437 a b) := tc_inv a b (p33132 a b)
theorem p33134 : (c7478 a b) * TCGen.eval a b TCGen.a = (c7479 a b) := rfl
theorem p33135 : (c7479 a b) * TCGen.eval a b TCGen.A = (c7478 a b) := tc_inv a b (p33134 a b)
theorem p33136 : (c7479 a b) * TCGen.eval a b TCGen.a = (c7480 a b) := rfl
theorem p33138 : (c7480 a b) * TCGen.eval a b TCGen.b = (c7481 a b) := rfl
theorem p33139 : (c7481 a b) * TCGen.eval a b TCGen.B = (c7480 a b) := tc_inv a b (p33138 a b)
theorem p33140 : (c7481 a b) * TCGen.eval a b TCGen.b = (c7482 a b) := rfl
theorem p33141 : (c7482 a b) * TCGen.eval a b TCGen.B = (c7481 a b) := tc_inv a b (p33140 a b)
theorem p33142 : (c7482 a b) * TCGen.eval a b TCGen.a = (c3875 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p772 a b)) (p33009 a b)) (p32935 a b)) (p33132 a b)) (p33134 a b)) (p33136 a b)) (p33138 a b)) (p33140 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p771 a b)) (p8795 a b)) (p28989 a b)) (p18028 a b)) (p10354 a b)) (p18066 a b)) (p12814 a b)) rfl
theorem p33143 : (c3875 a b) * TCGen.eval a b TCGen.A = (c7482 a b) := tc_inv a b (p33142 a b)
theorem p33144 : (c7461 a b) * TCGen.eval a b TCGen.A = (c7483 a b) := rfl
theorem p33145 : (c7483 a b) * TCGen.eval a b TCGen.a = (c7461 a b) := tc_inv a b (p33144 a b)
theorem p33146 : (c7462 a b) * TCGen.eval a b TCGen.B = (c7484 a b) := rfl
theorem p33148 : (c7484 a b) * TCGen.eval a b TCGen.A = (c7485 a b) := rfl
theorem p33149 : (c7485 a b) * TCGen.eval a b TCGen.a = (c7484 a b) := tc_inv a b (p33148 a b)
theorem p33150 : (c7484 a b) * TCGen.eval a b TCGen.a = (c7486 a b) := rfl
theorem p33151 : (c7486 a b) * TCGen.eval a b TCGen.A = (c7484 a b) := tc_inv a b (p33150 a b)
theorem p33152 : (c7486 a b) * TCGen.eval a b TCGen.B = (c7444 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p772 a b)) (p33009 a b)) (p33021 a b)) (p33144 a b)) (p33145 a b)) (p33023 a b)) (p33146 a b)) (p33148 a b)) (p33149 a b)) (p33150 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p772 a b)) (p32732 a b)) (p33015 a b)) (p32953 a b)) (p32952 a b)) rfl
theorem p33153 : (c7444 a b) * TCGen.eval a b TCGen.b = (c7486 a b) := tc_inv a b (p33152 a b)
theorem p33154 : (c7461 a b) * TCGen.eval a b TCGen.B = (c7487 a b) := rfl
theorem p33155 : (c7487 a b) * TCGen.eval a b TCGen.b = (c7461 a b) := tc_inv a b (p33154 a b)
theorem p33156 : (c7487 a b) * TCGen.eval a b TCGen.a = (c7488 a b) := rfl
theorem p33158 : (c7488 a b) * TCGen.eval a b TCGen.a = (c7489 a b) := rfl
theorem p33160 : (c7489 a b) * TCGen.eval a b TCGen.B = (c7490 a b) := rfl
theorem p33162 : (c7490 a b) * TCGen.eval a b TCGen.B = (c7491 a b) := rfl
theorem p33163 : (c7491 a b) * TCGen.eval a b TCGen.b = (c7490 a b) := tc_inv a b (p33162 a b)
theorem p33164 : (c7491 a b) * TCGen.eval a b TCGen.a = (c6101 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p772 a b)) (p33009 a b)) (p33021 a b)) (p33154 a b)) (p33156 a b)) (p33158 a b)) (p33160 a b)) (p33162 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p8905 a b)) (p8907 a b)) (p28989 a b)) (p18028 a b)) (p9286 a b)) (p24122 a b)) (p24366 a b)) rfl
theorem p33165 : (c6101 a b) * TCGen.eval a b TCGen.A = (c7491 a b) := tc_inv a b (p33164 a b)
theorem p33166 : (c2694 a b) * TCGen.eval a b TCGen.a = (c7492 a b) := rfl
theorem p33167 : (c7492 a b) * TCGen.eval a b TCGen.A = (c2694 a b) := tc_inv a b (p33166 a b)
theorem p33168 : (c7492 a b) * TCGen.eval a b TCGen.b = (c7493 a b) := rfl
theorem p33170 : (c7493 a b) * TCGen.eval a b TCGen.a = (c7494 a b) := rfl
theorem p33172 : (c7494 a b) * TCGen.eval a b TCGen.B = (c7495 a b) := rfl
theorem p33173 : (c7495 a b) * TCGen.eval a b TCGen.b = (c7494 a b) := tc_inv a b (p33172 a b)
theorem p33174 : (c7495 a b) * TCGen.eval a b TCGen.a = (c7496 a b) := rfl
theorem p33175 : (c7496 a b) * TCGen.eval a b TCGen.A = (c7495 a b) := tc_inv a b (p33174 a b)
theorem p33176 : (c7496 a b) * TCGen.eval a b TCGen.b = (c7497 a b) := rfl
theorem p33177 : (c7497 a b) * TCGen.eval a b TCGen.B = (c7496 a b) := tc_inv a b (p33176 a b)
theorem p33178 : (c7497 a b) * TCGen.eval a b TCGen.a = (c7498 a b) := rfl
theorem p33179 : (c7498 a b) * TCGen.eval a b TCGen.A = (c7497 a b) := tc_inv a b (p33178 a b)
theorem p33180 : (c7498 a b) * TCGen.eval a b TCGen.B = (c7499 a b) := rfl
theorem p33181 : (c7499 a b) * TCGen.eval a b TCGen.b = (c7498 a b) := tc_inv a b (p33180 a b)
theorem p33182 : (c7499 a b) * TCGen.eval a b TCGen.a = (c7441 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p772 a b)) (p32732 a b)) (p11397 a b)) (p8960 a b)) (p33166 a b)) (p33168 a b)) (p33170 a b)) (p33172 a b)) (p33174 a b)) (p33176 a b)) (p33178 a b)) (p33180 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p8905 a b)) (p24818 a b)) (p32945 a b)) rfl
theorem p33183 : (c7441 a b) * TCGen.eval a b TCGen.A = (c7499 a b) := tc_inv a b (p33182 a b)
theorem p33184 : (c7486 a b) * TCGen.eval a b TCGen.a = (c7500 a b) := rfl
theorem p33185 : (c7500 a b) * TCGen.eval a b TCGen.A = (c7486 a b) := tc_inv a b (p33184 a b)
theorem p33186 : (c7500 a b) * TCGen.eval a b TCGen.b = (c7501 a b) := rfl
theorem p33187 : (c7501 a b) * TCGen.eval a b TCGen.B = (c7500 a b) := tc_inv a b (p33186 a b)
theorem p33188 : (c7501 a b) * TCGen.eval a b TCGen.A = (c7502 a b) := rfl
theorem p33189 : (c7502 a b) * TCGen.eval a b TCGen.a = (c7501 a b) := tc_inv a b (p33188 a b)
theorem p33190 : (c7502 a b) * TCGen.eval a b TCGen.b = (c7079 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p772 a b)) (p32732 a b)) (p33015 a b)) (p33153 a b)) (p33184 a b)) (p33186 a b)) (p33188 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p771 a b)) (p29006 a b)) (p18384 a b)) (p18380 a b)) (p18348 a b)) (p18186 a b)) (p28808 a b)) (p28804 a b)) rfl
theorem p33191 : (c7079 a b) * TCGen.eval a b TCGen.B = (c7502 a b) := tc_inv a b (p33190 a b)
theorem p33192 : (c7444 a b) * TCGen.eval a b TCGen.B = (c7503 a b) := rfl
theorem p33194 : (c7503 a b) * TCGen.eval a b TCGen.a = (c7504 a b) := rfl
theorem p33196 : (c7504 a b) * TCGen.eval a b TCGen.b = (c7505 a b) := rfl
theorem p33198 : (c7505 a b) * TCGen.eval a b TCGen.A = (c7506 a b) := rfl
theorem p33200 : (c7506 a b) * TCGen.eval a b TCGen.B = (c7507 a b) := rfl
theorem p33202 : (c7507 a b) * TCGen.eval a b TCGen.a = (c7508 a b) := rfl
theorem p33204 : (c7508 a b) * TCGen.eval a b TCGen.b = (c7509 a b) := rfl
theorem p33206 : (c7509 a b) * TCGen.eval a b TCGen.A = (c7510 a b) := rfl
theorem p33208 : (c7510 a b) * TCGen.eval a b TCGen.B = (c7511 a b) := rfl
theorem p33210 : (c7511 a b) * TCGen.eval a b TCGen.a = (c5855 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p772 a b)) (p32732 a b)) (p33015 a b)) (p33192 a b)) (p33194 a b)) (p33196 a b)) (p33198 a b)) (p33200 a b)) (p33202 a b)) (p33204 a b)) (p33206 a b)) (p33208 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p8905 a b)) (p23416 a b)) (p23424 a b)) rfl
theorem p33211 : (c5855 a b) * TCGen.eval a b TCGen.A = (c7511 a b) := tc_inv a b (p33210 a b)
theorem p33212 : (c295 a b) * TCGen.eval a b TCGen.b = (c7512 a b) := rfl
theorem p33213 : (c7512 a b) * TCGen.eval a b TCGen.B = (c295 a b) := tc_inv a b (p33212 a b)
theorem p33214 : (c7512 a b) * TCGen.eval a b TCGen.b = (c7513 a b) := rfl
theorem p33216 : (c7513 a b) * TCGen.eval a b TCGen.a = (c7514 a b) := rfl
theorem p33218 : (c7514 a b) * TCGen.eval a b TCGen.b = (c7440 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p772 a b)) (p32732 a b)) (p11396 a b)) (p33033 a b)) (p776 a b)) (p778 a b)) (p33212 a b)) (p33214 a b)) (p33216 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c291 a b)) (p771 a b)) (p8795 a b)) (p8908 a b)) (p24818 a b)) (p32945 a b)) (p32943 a b)) rfl
theorem p33220 : (c294 a b) * TCGen.eval a b TCGen.a = (c7515 a b) := rfl
theorem p33221 : (c7515 a b) * TCGen.eval a b TCGen.A = (c294 a b) := tc_inv a b (p33220 a b)
theorem p33225 : (c1539 a b) * TCGen.eval a b TCGen.a = (c7517 a b) := rfl
theorem p33226 : (c7517 a b) * TCGen.eval a b TCGen.A = (c1539 a b) := tc_inv a b (p33225 a b)
theorem p33227 : (c7517 a b) * TCGen.eval a b TCGen.a = (c7518 a b) := rfl
theorem p33228 : (c7518 a b) * TCGen.eval a b TCGen.A = (c7517 a b) := tc_inv a b (p33227 a b)
theorem p33229 : (c7518 a b) * TCGen.eval a b TCGen.b = (c7477 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p33009 a b)) (p32893 a b)) (p32895 a b)) (p4312 a b)) (p33098 a b)) (p4703 a b)) (p33225 a b)) (p33227 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p774 a b)) (p32997 a b)) (p33127 a b)) rfl
theorem p33230 : (c7477 a b) * TCGen.eval a b TCGen.B = (c7518 a b) := tc_inv a b (p33229 a b)
theorem p33231 : (c7468 a b) * TCGen.eval a b TCGen.B = (c7519 a b) := rfl
theorem p33233 : (c7519 a b) * TCGen.eval a b TCGen.a = (c5886 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p33009 a b)) (p32893 a b)) (p32907 a b)) (p32909 a b)) (p33100 a b)) (p33231 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p32732 a b)) (p33015 a b)) (p32953 a b)) (p23498 a b)) (p23500 a b)) rfl
theorem p33234 : (c5886 a b) * TCGen.eval a b TCGen.A = (c7519 a b) := tc_inv a b (p33233 a b)
theorem p33235 : (c7478 a b) * TCGen.eval a b TCGen.A = (c7520 a b) := rfl
theorem p33236 : (c7520 a b) * TCGen.eval a b TCGen.a = (c7478 a b) := tc_inv a b (p33235 a b)
theorem p33237 : (c7520 a b) * TCGen.eval a b TCGen.a = (c7487 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p33009 a b)) (p32935 a b)) (p32933 a b)) (p32932 a b)) (p33132 a b)) (p33235 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p33009 a b)) (p33021 a b)) (p33144 a b)) (p33145 a b)) (p33154 a b)) rfl
theorem p33238 : (c7478 a b) = (c7487 a b) := tc_col a b rfl (p33236 a b) (p33237 a b)
theorem p33239 : (c7487 a b) = (c7478 a b) := tc_sym (p33238 a b)
theorem p33240 : (c7478 a b) = (c7487 a b) := tc_sym (p33239 a b)
theorem p33241 : (c7479 a b) = (c7488 a b) := tc_col a b (p33240 a b) (p33134 a b) (p33156 a b)
theorem p33242 : (c7488 a b) = (c7479 a b) := tc_sym (p33241 a b)
theorem p33243 : (c7478 a b) = (c7487 a b) := tc_sym (p33239 a b)
theorem p33244 : (c7478 a b) * TCGen.eval a b TCGen.b = (c7461 a b) := tc_cong a b (p33243 a b) (p33155 a b) rfl
theorem p33245 : (c7461 a b) * TCGen.eval a b TCGen.B = (c7478 a b) := tc_inv a b (p33244 a b)
theorem p33246 : (c7479 a b) = (c7488 a b) := tc_sym (p33242 a b)
theorem p33247 : (c7480 a b) = (c7489 a b) := tc_col a b (p33246 a b) (p33136 a b) (p33158 a b)
theorem p33248 : (c7489 a b) = (c7480 a b) := tc_sym (p33247 a b)
theorem p33249 : (c7480 a b) = (c7489 a b) := tc_sym (p33248 a b)
theorem p33250 : (c7480 a b) * TCGen.eval a b TCGen.B = (c7490 a b) := tc_cong a b (p33249 a b) (p33160 a b) rfl
theorem p33251 : (c7490 a b) * TCGen.eval a b TCGen.b = (c7480 a b) := tc_inv a b (p33250 a b)
theorem p33252 : (c7479 a b) * TCGen.eval a b TCGen.b = (c7521 a b) := rfl
theorem p33254 : (c7521 a b) * TCGen.eval a b TCGen.b = (c5797 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p33009 a b)) (p32935 a b)) (p33132 a b)) (p33134 a b)) (p33252 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p774 a b)) (p33034 a b)) (p11394 a b)) (p11392 a b)) (p22486 a b)) (p23224 a b)) rfl
theorem p33255 : (c5797 a b) * TCGen.eval a b TCGen.B = (c7521 a b) := tc_inv a b (p33254 a b)
theorem p33256 : (c7479 a b) * TCGen.eval a b TCGen.B = (c5796 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p33009 a b)) (p33021 a b)) (p33245 a b)) (p33134 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p32732 a b)) (p11396 a b)) (p11394 a b)) (p22814 a b)) (p22816 a b)) (p23224 a b)) (p23222 a b)) rfl
theorem p33257 : (c5796 a b) * TCGen.eval a b TCGen.b = (c7479 a b) := tc_inv a b (p33256 a b)
theorem p33258 : (c5852 a b) * TCGen.eval a b TCGen.a = (c7522 a b) := rfl
theorem p33260 : (c7522 a b) * TCGen.eval a b TCGen.a = (c7523 a b) := rfl
theorem p33261 : (c7523 a b) * TCGen.eval a b TCGen.A = (c7522 a b) := tc_inv a b (p33260 a b)
theorem p33262 : (c7523 a b) * TCGen.eval a b TCGen.b = (c7524 a b) := rfl
theorem p33263 : (c7524 a b) * TCGen.eval a b TCGen.B = (c7523 a b) := tc_inv a b (p33262 a b)
theorem p33264 : (c7524 a b) * TCGen.eval a b TCGen.a = (c7525 a b) := rfl
theorem p33265 : (c7525 a b) * TCGen.eval a b TCGen.A = (c7524 a b) := tc_inv a b (p33264 a b)
theorem p33266 : (c7525 a b) * TCGen.eval a b TCGen.a = (c7526 a b) := rfl
theorem p33267 : (c7526 a b) * TCGen.eval a b TCGen.A = (c7525 a b) := tc_inv a b (p33266 a b)
theorem p33268 : (c7526 a b) * TCGen.eval a b TCGen.a = (c7527 a b) := rfl
theorem p33269 : (c7527 a b) * TCGen.eval a b TCGen.A = (c7526 a b) := tc_inv a b (p33268 a b)
theorem p33270 : (c7527 a b) * TCGen.eval a b TCGen.b = (c7528 a b) := rfl
theorem p33271 : (c7528 a b) * TCGen.eval a b TCGen.B = (c7527 a b) := tc_inv a b (p33270 a b)
theorem p33272 : (c7528 a b) * TCGen.eval a b TCGen.a = (c7477 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p33009 a b)) (p32893 a b)) (p32741 a b)) (p8905 a b)) (p23416 a b)) (p33258 a b)) (p33260 a b)) (p33262 a b)) (p33264 a b)) (p33266 a b)) (p33268 a b)) (p33270 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p774 a b)) (p32997 a b)) (p33127 a b)) rfl
theorem p33273 : (c7477 a b) * TCGen.eval a b TCGen.A = (c7528 a b) := tc_inv a b (p33272 a b)
theorem p33274 : (c1439 a b) * TCGen.eval a b TCGen.b = (c7529 a b) := rfl
theorem p33275 : (c7529 a b) * TCGen.eval a b TCGen.B = (c1439 a b) := tc_inv a b (p33274 a b)
theorem p33276 : (c7529 a b) * TCGen.eval a b TCGen.A = (c7530 a b) := rfl
theorem p33277 : (c7530 a b) * TCGen.eval a b TCGen.a = (c7529 a b) := tc_inv a b (p33276 a b)
theorem p33278 : (c7530 a b) * TCGen.eval a b TCGen.a = (c7483 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p33009 a b)) (p32893 a b)) (p32895 a b)) (p21511 a b)) (p21512 a b)) (p4312 a b)) (p4314 a b)) (p32899 a b)) (p32900 a b)) (p4316 a b)) (p33274 a b)) (p33276 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p33009 a b)) (p33021 a b)) (p33144 a b)) rfl
theorem p33279 : (c7529 a b) = (c7483 a b) := tc_col a b rfl (p33277 a b) (p33278 a b)
theorem p33280 : (c7483 a b) = (c7529 a b) := tc_sym (p33279 a b)
theorem p33281 : (c7529 a b) = (c7483 a b) := tc_sym (p33280 a b)
theorem p33282 : (c7483 a b) = (c7529 a b) := tc_sym (p33281 a b)
theorem p33283 : (c7483 a b) * TCGen.eval a b TCGen.A = (c7530 a b) := tc_cong a b (p33282 a b) (p33276 a b) rfl
theorem p33284 : (c7530 a b) * TCGen.eval a b TCGen.a = (c7483 a b) := tc_inv a b (p33283 a b)
theorem p33285 : (c7483 a b) = (c7529 a b) := tc_sym (p33281 a b)
theorem p33286 : (c7483 a b) * TCGen.eval a b TCGen.B = (c1439 a b) := tc_cong a b (p33285 a b) (p33275 a b) rfl
theorem p33287 : (c1439 a b) * TCGen.eval a b TCGen.b = (c7483 a b) := tc_inv a b (p33286 a b)
theorem p33288 : (c1435 a b) * TCGen.eval a b TCGen.a = (c7531 a b) := rfl
theorem p33289 : (c7531 a b) * TCGen.eval a b TCGen.A = (c1435 a b) := tc_inv a b (p33288 a b)
theorem p33290 : (c7531 a b) * TCGen.eval a b TCGen.a = (c7532 a b) := rfl
theorem p33291 : (c7532 a b) * TCGen.eval a b TCGen.A = (c7531 a b) := tc_inv a b (p33290 a b)
theorem p33292 : (c7532 a b) * TCGen.eval a b TCGen.b = (c7533 a b) := rfl
theorem p33294 : (c7533 a b) * TCGen.eval a b TCGen.b = (c7534 a b) := rfl
theorem p33296 : (c7534 a b) * TCGen.eval a b TCGen.a = (c7535 a b) := rfl
theorem p33298 : (c7535 a b) * TCGen.eval a b TCGen.a = (c7536 a b) := rfl
theorem p33300 : (c7536 a b) * TCGen.eval a b TCGen.b = (c7537 a b) := rfl
theorem p33301 : (c7537 a b) * TCGen.eval a b TCGen.B = (c7536 a b) := tc_inv a b (p33300 a b)
theorem p33302 : (c7537 a b) * TCGen.eval a b TCGen.b = (c7538 a b) := rfl
theorem p33303 : (c7538 a b) * TCGen.eval a b TCGen.B = (c7537 a b) := tc_inv a b (p33302 a b)
theorem p33304 : (c7538 a b) * TCGen.eval a b TCGen.a = (c3513 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p33009 a b)) (p32893 a b)) (p32895 a b)) (p4311 a b)) (p33288 a b)) (p33290 a b)) (p33292 a b)) (p33294 a b)) (p33296 a b)) (p33298 a b)) (p33300 a b)) (p33302 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p774 a b)) (p33034 a b)) (p11394 a b)) rfl
theorem p33305 : (c3513 a b) * TCGen.eval a b TCGen.A = (c7538 a b) := tc_inv a b (p33304 a b)
theorem p33306 : (c7428 a b) * TCGen.eval a b TCGen.B = (c7539 a b) := rfl
theorem p33307 : (c7539 a b) * TCGen.eval a b TCGen.b = (c7428 a b) := tc_inv a b (p33306 a b)
theorem p33308 : (c7539 a b) * TCGen.eval a b TCGen.A = (c7540 a b) := rfl
theorem p33309 : (c7540 a b) * TCGen.eval a b TCGen.a = (c7539 a b) := tc_inv a b (p33308 a b)
theorem p33310 : (c7540 a b) * TCGen.eval a b TCGen.a = (c5514 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p33009 a b)) (p32893 a b)) (p32907 a b)) (p32979 a b)) (p32978 a b)) (p32909 a b)) (p33306 a b)) (p33308 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p33009 a b)) (p32935 a b)) (p32933 a b)) (p21566 a b)) (p21565 a b)) (p21567 a b)) (p21569 a b)) rfl
theorem p33311 : (c7539 a b) = (c5514 a b) := tc_col a b rfl (p33309 a b) (p33310 a b)
theorem p33312 : (c5514 a b) = (c7539 a b) := tc_sym (p33311 a b)
theorem p33313 : (c7539 a b) = (c5514 a b) := tc_sym (p33312 a b)
theorem p33317 : (c5514 a b) = (c7539 a b) := tc_sym (p33313 a b)
theorem p33318 : (c5514 a b) * TCGen.eval a b TCGen.b = (c7428 a b) := tc_cong a b (p33317 a b) (p33307 a b) rfl
theorem p33320 : (c7532 a b) * TCGen.eval a b TCGen.B = (c7541 a b) := rfl
theorem p33322 : (c7541 a b) * TCGen.eval a b TCGen.B = (c7542 a b) := rfl
theorem p33324 : (c7542 a b) * TCGen.eval a b TCGen.a = (c7543 a b) := rfl
theorem p33326 : (c7543 a b) * TCGen.eval a b TCGen.a = (c7544 a b) := rfl
theorem p33328 : (c7544 a b) * TCGen.eval a b TCGen.B = (c7545 a b) := rfl
theorem p33330 : (c7545 a b) * TCGen.eval a b TCGen.B = (c7538 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p33009 a b)) (p32893 a b)) (p32907 a b)) (p32999 a b)) (p33288 a b)) (p33290 a b)) (p33320 a b)) (p33322 a b)) (p33324 a b)) (p33326 a b)) (p33328 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p32732 a b)) (p11396 a b)) (p11394 a b)) (p33305 a b)) rfl
theorem p33331 : (c7538 a b) * TCGen.eval a b TCGen.b = (c7545 a b) := tc_inv a b (p33330 a b)
theorem p33332 : (c3471 a b) * TCGen.eval a b TCGen.B = (c7546 a b) := rfl
theorem p33333 : (c7546 a b) * TCGen.eval a b TCGen.b = (c3471 a b) := tc_inv a b (p33332 a b)
theorem p33334 : (c7546 a b) * TCGen.eval a b TCGen.a = (c7547 a b) := rfl
theorem p33336 : (c7547 a b) * TCGen.eval a b TCGen.b = (c7548 a b) := rfl
theorem p33337 : (c7548 a b) * TCGen.eval a b TCGen.B = (c7547 a b) := tc_inv a b (p33336 a b)
theorem p33338 : (c7548 a b) * TCGen.eval a b TCGen.a = (c7549 a b) := rfl
theorem p33339 : (c7549 a b) * TCGen.eval a b TCGen.A = (c7548 a b) := tc_inv a b (p33338 a b)
theorem p33340 : (c7549 a b) * TCGen.eval a b TCGen.B = (c7550 a b) := rfl
theorem p33341 : (c7550 a b) * TCGen.eval a b TCGen.b = (c7549 a b) := tc_inv a b (p33340 a b)
theorem p33342 : (c7550 a b) * TCGen.eval a b TCGen.a = (c7551 a b) := rfl
theorem p33344 : (c7551 a b) * TCGen.eval a b TCGen.b = (c7552 a b) := rfl
theorem p33346 : (c7552 a b) * TCGen.eval a b TCGen.a = (c7553 a b) := rfl
theorem p33348 : (c7553 a b) * TCGen.eval a b TCGen.B = (c7554 a b) := rfl
theorem p33349 : (c7554 a b) * TCGen.eval a b TCGen.b = (c7553 a b) := tc_inv a b (p33348 a b)
theorem p33350 : (c7554 a b) * TCGen.eval a b TCGen.a = (c7503 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p33009 a b)) (p32935 a b)) (p33019 a b)) (p33332 a b)) (p33334 a b)) (p33336 a b)) (p33338 a b)) (p33340 a b)) (p33342 a b)) (p33344 a b)) (p33346 a b)) (p33348 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p32732 a b)) (p33015 a b)) (p33192 a b)) rfl
theorem p33351 : (c7503 a b) * TCGen.eval a b TCGen.A = (c7554 a b) := tc_inv a b (p33350 a b)
theorem p33352 : (c5513 a b) * TCGen.eval a b TCGen.a = (c7555 a b) := rfl
theorem p33354 : (c7555 a b) * TCGen.eval a b TCGen.b = (c7556 a b) := rfl
theorem p33355 : (c7556 a b) * TCGen.eval a b TCGen.B = (c7555 a b) := tc_inv a b (p33354 a b)
theorem p33356 : (c7556 a b) * TCGen.eval a b TCGen.A = (c7557 a b) := rfl
theorem p33357 : (c7557 a b) * TCGen.eval a b TCGen.a = (c7556 a b) := tc_inv a b (p33356 a b)
theorem p33358 : (c7557 a b) * TCGen.eval a b TCGen.b = (c7558 a b) := rfl
theorem p33359 : (c7558 a b) * TCGen.eval a b TCGen.B = (c7557 a b) := tc_inv a b (p33358 a b)
theorem p33360 : (c7558 a b) * TCGen.eval a b TCGen.a = (c7559 a b) := rfl
theorem p33361 : (c7559 a b) * TCGen.eval a b TCGen.A = (c7558 a b) := tc_inv a b (p33360 a b)
theorem p33362 : (c7559 a b) * TCGen.eval a b TCGen.b = (c7560 a b) := rfl
theorem p33363 : (c7560 a b) * TCGen.eval a b TCGen.B = (c7559 a b) := tc_inv a b (p33362 a b)
theorem p33364 : (c7560 a b) * TCGen.eval a b TCGen.A = (c7561 a b) := rfl
theorem p33365 : (c7561 a b) * TCGen.eval a b TCGen.a = (c7560 a b) := tc_inv a b (p33364 a b)
theorem p33366 : (c7561 a b) * TCGen.eval a b TCGen.b = (c7562 a b) := rfl
theorem p33367 : (c7562 a b) * TCGen.eval a b TCGen.B = (c7561 a b) := tc_inv a b (p33366 a b)
theorem p33368 : (c7562 a b) * TCGen.eval a b TCGen.a = (c6262 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p33009 a b)) (p32935 a b)) (p32933 a b)) (p21567 a b)) (p33352 a b)) (p33354 a b)) (p33356 a b)) (p33358 a b)) (p33360 a b)) (p33362 a b)) (p33364 a b)) (p33366 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p774 a b)) (p776 a b)) (p33017 a b)) rfl
theorem p33369 : (c6262 a b) * TCGen.eval a b TCGen.A = (c7562 a b) := tc_inv a b (p33368 a b)
theorem p33370 : (c5512 a b) * TCGen.eval a b TCGen.B = (c7563 a b) := rfl
theorem p33372 : (c7563 a b) * TCGen.eval a b TCGen.a = (c7564 a b) := rfl
theorem p33373 : (c7564 a b) * TCGen.eval a b TCGen.A = (c7563 a b) := tc_inv a b (p33372 a b)
theorem p33374 : (c7564 a b) * TCGen.eval a b TCGen.b = (c7565 a b) := rfl
theorem p33375 : (c7565 a b) * TCGen.eval a b TCGen.B = (c7564 a b) := tc_inv a b (p33374 a b)
theorem p33376 : (c7565 a b) * TCGen.eval a b TCGen.A = (c7566 a b) := rfl
theorem p33377 : (c7566 a b) * TCGen.eval a b TCGen.a = (c7565 a b) := tc_inv a b (p33376 a b)
theorem p33378 : (c7566 a b) * TCGen.eval a b TCGen.B = (c7567 a b) := rfl
theorem p33379 : (c7567 a b) * TCGen.eval a b TCGen.b = (c7566 a b) := tc_inv a b (p33378 a b)
theorem p33380 : (c7567 a b) * TCGen.eval a b TCGen.a = (c7568 a b) := rfl
theorem p33381 : (c7568 a b) * TCGen.eval a b TCGen.A = (c7567 a b) := tc_inv a b (p33380 a b)
theorem p33382 : (c7568 a b) * TCGen.eval a b TCGen.b = (c7569 a b) := rfl
theorem p33383 : (c7569 a b) * TCGen.eval a b TCGen.B = (c7568 a b) := tc_inv a b (p33382 a b)
theorem p33384 : (c7569 a b) * TCGen.eval a b TCGen.A = (c2696 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p33009 a b)) (p32935 a b)) (p32933 a b)) (p33370 a b)) (p33372 a b)) (p33374 a b)) (p33376 a b)) (p33378 a b)) (p33380 a b)) (p33382 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p32732 a b)) (p11397 a b)) (p8960 a b)) (p8958 a b)) (p33052 a b)) rfl
theorem p33385 : (c2696 a b) * TCGen.eval a b TCGen.a = (c7569 a b) := tc_inv a b (p33384 a b)
theorem p33386 : (c7462 a b) * TCGen.eval a b TCGen.b = (c7570 a b) := rfl
theorem p33388 : (c7570 a b) * TCGen.eval a b TCGen.b = (c7571 a b) := rfl
theorem p33390 : (c7571 a b) * TCGen.eval a b TCGen.b = (c7572 a b) := rfl
theorem p33391 : (c7572 a b) * TCGen.eval a b TCGen.B = (c7571 a b) := tc_inv a b (p33390 a b)
theorem p33392 : (c7572 a b) * TCGen.eval a b TCGen.a = (c7573 a b) := rfl
theorem p33393 : (c7573 a b) * TCGen.eval a b TCGen.A = (c7572 a b) := tc_inv a b (p33392 a b)
theorem p33394 : (c7573 a b) * TCGen.eval a b TCGen.b = (c7574 a b) := rfl
theorem p33395 : (c7574 a b) * TCGen.eval a b TCGen.B = (c7573 a b) := tc_inv a b (p33394 a b)
theorem p33396 : (c7574 a b) * TCGen.eval a b TCGen.b = (c7503 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p33009 a b)) (p32935 a b)) (p33132 a b)) (p33244 a b)) (p33023 a b)) (p33386 a b)) (p33388 a b)) (p33390 a b)) (p33392 a b)) (p33394 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p774 a b)) (p33034 a b)) (p11395 a b)) (p33015 a b)) (p33192 a b)) rfl
theorem p33397 : (c7503 a b) * TCGen.eval a b TCGen.B = (c7574 a b) := tc_inv a b (p33396 a b)
theorem p33398 : (c7546 a b) * TCGen.eval a b TCGen.B = (c7575 a b) := rfl
theorem p33400 : (c7575 a b) * TCGen.eval a b TCGen.B = (c7576 a b) := rfl
theorem p33402 : (c7576 a b) * TCGen.eval a b TCGen.a = (c7577 a b) := rfl
theorem p33404 : (c7577 a b) * TCGen.eval a b TCGen.B = (c7578 a b) := rfl
theorem p33406 : (c7578 a b) * TCGen.eval a b TCGen.B = (c7459 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p33009 a b)) (p33021 a b)) (p33245 a b)) (p33133 a b)) (p33019 a b)) (p33332 a b)) (p33398 a b)) (p33400 a b)) (p33402 a b)) (p33404 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c292 a b)) (p32732 a b)) (p11396 a b)) (p33033 a b)) (p32997 a b)) (p32995 a b)) rfl
theorem p33407 : (c7459 a b) * TCGen.eval a b TCGen.b = (c7578 a b) := tc_inv a b (p33406 a b)
theorem p33408 : (c7475 a b) * TCGen.eval a b TCGen.a = (c7579 a b) := rfl
theorem p33411 : (c7484 a b) * TCGen.eval a b TCGen.B = (c7580 a b) := rfl
theorem p33412 : (c7580 a b) * TCGen.eval a b TCGen.b = (c7484 a b) := tc_inv a b (p33411 a b)
theorem p33414 : (c7475 a b) * TCGen.eval a b TCGen.B = (c7581 a b) := rfl
theorem p33417 : (c3470 a b) * TCGen.eval a b TCGen.b = (c7582 a b) := rfl
theorem p33418 : (c7582 a b) * TCGen.eval a b TCGen.B = (c3470 a b) := tc_inv a b (p33417 a b)
theorem p33420 : (c7486 a b) * TCGen.eval a b TCGen.b = (c7583 a b) := rfl
theorem p33423 : (c7515 a b) * TCGen.eval a b TCGen.a = (c7460 a b) := tc_ded a b [TCGen.a, TCGen.a] [TCGen.A] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_nil a b (c293 a b)) (p776 a b)) (p33220 a b)) (path_step a b (path_nil a b (c293 a b)) (p32997 a b)) rfl
theorem p33424 : (c7515 a b) = (c7477 a b) := tc_col_i a b (p33423 a b) (p33127 a b) rfl
theorem p33425 : (c7477 a b) = (c7515 a b) := tc_sym (p33424 a b)
theorem p33426 : (c7515 a b) = (c7477 a b) := tc_sym (p33425 a b)
theorem p33427 : (c7477 a b) = (c7515 a b) := tc_sym (p33426 a b)
theorem p33428 : (c7528 a b) = (c294 a b) := tc_col a b (p33427 a b) (p33273 a b) (p33221 a b)
theorem p33429 : (c294 a b) = (c7528 a b) := tc_sym (p33428 a b)
theorem p33430 : (c7528 a b) = (c294 a b) := tc_sym (p33429 a b)
theorem p33431 : (c294 a b) = (c7528 a b) := tc_sym (p33430 a b)
theorem p33432 : (c294 a b) * TCGen.eval a b TCGen.a = (c7477 a b) := tc_cong a b (p33431 a b) (p33272 a b) rfl
theorem p33433 : (c7477 a b) * TCGen.eval a b TCGen.A = (c294 a b) := tc_inv a b (p33432 a b)
theorem p33434 : (c294 a b) = (c7528 a b) := tc_sym (p33430 a b)
theorem p33435 : (c6262 a b) = (c7527 a b) := tc_col a b (p33434 a b) (p33017 a b) (p33271 a b)
theorem p33436 : (c7527 a b) = (c6262 a b) := tc_sym (p33435 a b)
theorem p33437 : (c6262 a b) = (c7527 a b) := tc_sym (p33436 a b)
theorem p33438 : (c7562 a b) = (c7526 a b) := tc_col a b (p33437 a b) (p33369 a b) (p33269 a b)
theorem p33439 : (c7526 a b) = (c7562 a b) := tc_sym (p33438 a b)
theorem p33440 : (c7562 a b) = (c7526 a b) := tc_sym (p33439 a b)
theorem p33441 : (c7526 a b) = (c7562 a b) := tc_sym (p33440 a b)
theorem p33442 : (c7526 a b) * TCGen.eval a b TCGen.a = (c6262 a b) := tc_cong a b (p33441 a b) (p33368 a b) rfl
theorem p33443 : (c6262 a b) * TCGen.eval a b TCGen.A = (c7526 a b) := tc_inv a b (p33442 a b)
theorem p33444 : (c7526 a b) = (c7562 a b) := tc_sym (p33440 a b)
theorem p33445 : (c7526 a b) * TCGen.eval a b TCGen.B = (c7561 a b) := tc_cong a b (p33444 a b) (p33367 a b) rfl
theorem p33447 : (c7477 a b) * TCGen.eval a b TCGen.b = (c7584 a b) := rfl
theorem p33449 : (c7584 a b) * TCGen.eval a b TCGen.a = (c7585 a b) := rfl
theorem p33459 : (c7518 a b) * TCGen.eval a b TCGen.a = (c1538 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c293 a b)) (p776 a b)) (p33432 a b)) (p33230 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c293 a b)) (p775 a b)) (p773 a b)) (p32740 a b)) (p32895 a b)) (p21511 a b)) (p4705 a b)) (p4703 a b)) (p4701 a b)) rfl
theorem p33461 : (c295 a b) * TCGen.eval a b TCGen.A = (c7589 a b) := rfl
theorem p33462 : (c7589 a b) * TCGen.eval a b TCGen.a = (c295 a b) := tc_inv a b (p33461 a b)
theorem p33463 : (c295 a b) * TCGen.eval a b TCGen.b = (c6261 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c293 a b)) (p776 a b)) (p778 a b)) (p33461 a b)) (p33462 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c293 a b)) (p776 a b)) (p33017 a b)) (p33443 a b)) (p33442 a b)) (p24812 a b)) (p24810 a b)) (p24809 a b)) rfl
theorem p33464 : (c7512 a b) = (c6261 a b) := tc_col a b rfl (p33212 a b) (p33463 a b)
theorem p33465 : (c6261 a b) = (c7512 a b) := tc_sym (p33464 a b)
theorem p33466 : (c7512 a b) = (c6261 a b) := tc_sym (p33465 a b)
theorem p33467 : (c6261 a b) = (c7512 a b) := tc_sym (p33466 a b)
theorem p33468 : (c6262 a b) = (c7513 a b) := tc_col a b (p33467 a b) (p24811 a b) (p33214 a b)
theorem p33469 : (c7513 a b) = (c6262 a b) := tc_sym (p33468 a b)
theorem p33470 : (c6261 a b) = (c7512 a b) := tc_sym (p33466 a b)
theorem p33471 : (c6261 a b) * TCGen.eval a b TCGen.B = (c295 a b) := tc_cong a b (p33470 a b) (p33213 a b) rfl
theorem p33472 : (c295 a b) * TCGen.eval a b TCGen.b = (c6261 a b) := tc_inv a b (p33471 a b)
theorem p33473 : (c6262 a b) = (c7513 a b) := tc_sym (p33469 a b)
theorem p33474 : (c6263 a b) = (c7514 a b) := tc_col a b (p33473 a b) (p24813 a b) (p33216 a b)
theorem p33475 : (c7514 a b) = (c6263 a b) := tc_sym (p33474 a b)
theorem p33476 : (c6263 a b) = (c7514 a b) := tc_sym (p33475 a b)
theorem p33477 : (c7443 a b) = (c7440 a b) := tc_col a b (p33476 a b) (p32951 a b) (p33218 a b)
theorem p33478 : (c7440 a b) = (c7443 a b) := tc_sym (p33477 a b)
theorem p33479 : (c7443 a b) = (c7440 a b) := tc_sym (p33478 a b)
theorem p33480 : (c7440 a b) = (c7443 a b) := tc_sym (p33479 a b)
theorem p33481 : (c7439 a b) = (c7442 a b) := tc_col a b (p33480 a b) (p32941 a b) (p32949 a b)
theorem p33482 : (c7442 a b) = (c7439 a b) := tc_sym (p33481 a b)
theorem p33483 : (c7440 a b) = (c7443 a b) := tc_sym (p33479 a b)
theorem p33484 : (c7440 a b) * TCGen.eval a b TCGen.B = (c6263 a b) := tc_cong a b (p33483 a b) (p32950 a b) rfl
theorem p33485 : (c6263 a b) * TCGen.eval a b TCGen.b = (c7440 a b) := tc_inv a b (p33484 a b)
theorem p33486 : (c7439 a b) = (c7442 a b) := tc_sym (p33482 a b)
theorem p33487 : (c7439 a b) * TCGen.eval a b TCGen.b = (c4604 a b) := tc_cong a b (p33486 a b) (p32947 a b) rfl
theorem p33488 : (c4604 a b) * TCGen.eval a b TCGen.B = (c7439 a b) := tc_inv a b (p33487 a b)
theorem p33489 : (c6261 a b) * TCGen.eval a b TCGen.a = (c7590 a b) := rfl
theorem p33490 : (c7590 a b) * TCGen.eval a b TCGen.A = (c6261 a b) := tc_inv a b (p33489 a b)
theorem p33491 : (c7590 a b) * TCGen.eval a b TCGen.b = (c7591 a b) := rfl
theorem p33493 : (c7591 a b) * TCGen.eval a b TCGen.b = (c7592 a b) := rfl
theorem p33495 : (c7592 a b) * TCGen.eval a b TCGen.a = (c7574 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c293 a b)) (p776 a b)) (p778 a b)) (p33472 a b)) (p33489 a b)) (p33491 a b)) (p33493 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c293 a b)) (p33034 a b)) (p11395 a b)) (p33015 a b)) (p33192 a b)) (p33397 a b)) rfl
theorem p33497 : (c7590 a b) * TCGen.eval a b TCGen.B = (c7593 a b) := rfl
theorem p33499 : (c7593 a b) * TCGen.eval a b TCGen.B = (c7594 a b) := rfl
theorem p33501 : (c7594 a b) * TCGen.eval a b TCGen.a = (c7583 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c293 a b)) (p776 a b)) (p33017 a b)) (p24812 a b)) (p33489 a b)) (p33497 a b)) (p33499 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c293 a b)) (p775 a b)) (p32732 a b)) (p33015 a b)) (p33153 a b)) (p33420 a b)) rfl
theorem p33503 : (c7458 a b) * TCGen.eval a b TCGen.a = (c7595 a b) := rfl
theorem p33505 : (c7595 a b) * TCGen.eval a b TCGen.a = (c7596 a b) := rfl
theorem p33507 : (c7596 a b) * TCGen.eval a b TCGen.b = (c7597 a b) := rfl
theorem p33509 : (c7597 a b) * TCGen.eval a b TCGen.a = (c7598 a b) := rfl
theorem p33511 : (c7598 a b) * TCGen.eval a b TCGen.a = (c7599 a b) := rfl
theorem p33513 : (c7599 a b) * TCGen.eval a b TCGen.a = (c7600 a b) := rfl
theorem p33514 : (c7600 a b) * TCGen.eval a b TCGen.A = (c7599 a b) := tc_inv a b (p33513 a b)
theorem p33515 : (c7600 a b) * TCGen.eval a b TCGen.b = (c7601 a b) := rfl
theorem p33516 : (c7601 a b) * TCGen.eval a b TCGen.B = (c7600 a b) := tc_inv a b (p33515 a b)
theorem p33517 : (c7601 a b) * TCGen.eval a b TCGen.a = (c7538 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c293 a b)) (p776 a b)) (p33432 a b)) (p33128 a b)) (p32995 a b)) (p32993 a b)) (p33503 a b)) (p33505 a b)) (p33507 a b)) (p33509 a b)) (p33511 a b)) (p33513 a b)) (p33515 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c293 a b)) (p33034 a b)) (p11394 a b)) (p33305 a b)) rfl
theorem p33518 : (c7538 a b) * TCGen.eval a b TCGen.A = (c7601 a b) := tc_inv a b (p33517 a b)
theorem p33519 : (c7579 a b) * TCGen.eval a b TCGen.a = (c3469 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c293 a b)) (p776 a b)) (p33432 a b)) (p33128 a b)) (p33130 a b)) (p33408 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c293 a b)) (p775 a b)) (p773 a b)) (p32740 a b)) (p32892 a b)) (p32935 a b)) (p32933 a b)) (p21566 a b)) (p11196 a b)) (p11194 a b)) (p11192 a b)) rfl
theorem p33521 : (c7584 a b) * TCGen.eval a b TCGen.A = (c7602 a b) := rfl
theorem p33522 : (c7602 a b) * TCGen.eval a b TCGen.a = (c7584 a b) := tc_inv a b (p33521 a b)
theorem p33529 : (c7584 a b) * TCGen.eval a b TCGen.b = (c7605 a b) := rfl
theorem p33530 : (c7605 a b) * TCGen.eval a b TCGen.B = (c7584 a b) := tc_inv a b (p33529 a b)
theorem p33531 : (c7605 a b) * TCGen.eval a b TCGen.a = (c7606 a b) := rfl
theorem p33533 : (c7606 a b) * TCGen.eval a b TCGen.a = (c7607 a b) := rfl
theorem p33535 : (c7607 a b) * TCGen.eval a b TCGen.b = (c7608 a b) := rfl
theorem p33537 : (c7608 a b) * TCGen.eval a b TCGen.b = (c7609 a b) := rfl
theorem p33539 : (c7609 a b) * TCGen.eval a b TCGen.a = (c7610 a b) := rfl
theorem p33541 : (c7610 a b) * TCGen.eval a b TCGen.a = (c7611 a b) := rfl
theorem p33542 : (c7611 a b) * TCGen.eval a b TCGen.A = (c7610 a b) := tc_inv a b (p33541 a b)
theorem p33543 : (c7611 a b) * TCGen.eval a b TCGen.b = (c7612 a b) := rfl
theorem p33544 : (c7612 a b) * TCGen.eval a b TCGen.B = (c7611 a b) := tc_inv a b (p33543 a b)
theorem p33545 : (c7612 a b) * TCGen.eval a b TCGen.b = (c5884 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c293 a b)) (p776 a b)) (p33432 a b)) (p33447 a b)) (p33529 a b)) (p33531 a b)) (p33533 a b)) (p33535 a b)) (p33537 a b)) (p33539 a b)) (p33541 a b)) (p33543 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c293 a b)) (p33034 a b)) (p11395 a b)) (p33015 a b)) (p32953 a b)) rfl
theorem p33546 : (c5884 a b) * TCGen.eval a b TCGen.B = (c7612 a b) := tc_inv a b (p33545 a b)
theorem p33547 : (c1537 a b) * TCGen.eval a b TCGen.a = (c7613 a b) := rfl
theorem p33548 : (c7613 a b) * TCGen.eval a b TCGen.A = (c1537 a b) := tc_inv a b (p33547 a b)
theorem p33549 : (c7613 a b) * TCGen.eval a b TCGen.B = (c7614 a b) := rfl
theorem p33550 : (c7614 a b) * TCGen.eval a b TCGen.b = (c7613 a b) := tc_inv a b (p33549 a b)
theorem p33551 : (c7614 a b) * TCGen.eval a b TCGen.A = (c7615 a b) := rfl
theorem p33552 : (c7615 a b) * TCGen.eval a b TCGen.a = (c7614 a b) := tc_inv a b (p33551 a b)
theorem p33553 : (c7615 a b) * TCGen.eval a b TCGen.a = (c7589 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c293 a b)) (p776 a b)) (p33432 a b)) (p33230 a b)) (p33228 a b)) (p33227 a b)) (p33459 a b)) (p4699 a b)) (p4697 a b)) (p4696 a b)) (p33547 a b)) (p33549 a b)) (p33551 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c293 a b)) (p776 a b)) (p778 a b)) (p33461 a b)) rfl
theorem p33554 : (c7614 a b) = (c7589 a b) := tc_col a b rfl (p33552 a b) (p33553 a b)
theorem p33555 : (c7589 a b) = (c7614 a b) := tc_sym (p33554 a b)
theorem p33556 : (c7614 a b) = (c7589 a b) := tc_sym (p33555 a b)
theorem p33557 : (c7589 a b) = (c7614 a b) := tc_sym (p33556 a b)
theorem p33558 : (c7589 a b) * TCGen.eval a b TCGen.A = (c7615 a b) := tc_cong a b (p33557 a b) (p33551 a b) rfl
theorem p33560 : (c7589 a b) = (c7614 a b) := tc_sym (p33556 a b)
theorem p33561 : (c7589 a b) * TCGen.eval a b TCGen.b = (c7613 a b) := tc_cong a b (p33560 a b) (p33550 a b) rfl
theorem p33563 : (c7518 a b) * TCGen.eval a b TCGen.B = (c7616 a b) := rfl
theorem p33564 : (c7616 a b) * TCGen.eval a b TCGen.b = (c7518 a b) := tc_inv a b (p33563 a b)
theorem p33565 : (c7616 a b) * TCGen.eval a b TCGen.a = (c7617 a b) := rfl
theorem p33567 : (c7617 a b) * TCGen.eval a b TCGen.a = (c7618 a b) := rfl
theorem p33569 : (c7618 a b) * TCGen.eval a b TCGen.B = (c7619 a b) := rfl
theorem p33571 : (c7619 a b) * TCGen.eval a b TCGen.B = (c7620 a b) := rfl
theorem p33573 : (c7620 a b) * TCGen.eval a b TCGen.a = (c7621 a b) := rfl
theorem p33575 : (c7621 a b) * TCGen.eval a b TCGen.a = (c7622 a b) := rfl
theorem p33576 : (c7622 a b) * TCGen.eval a b TCGen.A = (c7621 a b) := tc_inv a b (p33575 a b)
theorem p33577 : (c7622 a b) * TCGen.eval a b TCGen.B = (c5885 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c293 a b)) (p776 a b)) (p33432 a b)) (p33230 a b)) (p33563 a b)) (p33565 a b)) (p33567 a b)) (p33569 a b)) (p33571 a b)) (p33573 a b)) (p33575 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c293 a b)) (p775 a b)) (p32732 a b)) (p33015 a b)) (p32953 a b)) (p23498 a b)) rfl
theorem p33578 : (c5885 a b) * TCGen.eval a b TCGen.b = (c7622 a b) := tc_inv a b (p33577 a b)
theorem p33579 : (c7613 a b) * TCGen.eval a b TCGen.a = (c7623 a b) := rfl
theorem p33581 : (c7623 a b) * TCGen.eval a b TCGen.b = (c7624 a b) := rfl
theorem p33583 : (c7624 a b) * TCGen.eval a b TCGen.A = (c7625 a b) := rfl
theorem p33585 : (c7625 a b) * TCGen.eval a b TCGen.b = (c7626 a b) := rfl
theorem p33587 : (c7626 a b) * TCGen.eval a b TCGen.a = (c7627 a b) := rfl
theorem p33588 : (c7627 a b) * TCGen.eval a b TCGen.A = (c7626 a b) := tc_inv a b (p33587 a b)
theorem p33589 : (c7627 a b) * TCGen.eval a b TCGen.b = (c7628 a b) := rfl
theorem p33590 : (c7628 a b) * TCGen.eval a b TCGen.B = (c7627 a b) := tc_inv a b (p33589 a b)
theorem p33591 : (c7628 a b) * TCGen.eval a b TCGen.A = (c7629 a b) := rfl
theorem p33592 : (c7629 a b) * TCGen.eval a b TCGen.a = (c7628 a b) := tc_inv a b (p33591 a b)
theorem p33593 : (c7629 a b) * TCGen.eval a b TCGen.b = (c7630 a b) := rfl
theorem p33594 : (c7630 a b) * TCGen.eval a b TCGen.B = (c7629 a b) := tc_inv a b (p33593 a b)
theorem p33595 : (c7630 a b) * TCGen.eval a b TCGen.a = (c7467 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c293 a b)) (p776 a b)) (p778 a b)) (p33461 a b)) (p33561 a b)) (p33579 a b)) (p33581 a b)) (p33583 a b)) (p33585 a b)) (p33587 a b)) (p33589 a b)) (p33591 a b)) (p33593 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c293 a b)) (p33034 a b)) (p33086 a b)) (p33094 a b)) rfl
theorem p33596 : (c7467 a b) * TCGen.eval a b TCGen.A = (c7630 a b) := tc_inv a b (p33595 a b)
theorem p33597 : (c7589 a b) * TCGen.eval a b TCGen.B = (c7631 a b) := rfl
theorem p33599 : (c7631 a b) * TCGen.eval a b TCGen.a = (c7632 a b) := rfl
theorem p33600 : (c7632 a b) * TCGen.eval a b TCGen.A = (c7631 a b) := tc_inv a b (p33599 a b)
theorem p33601 : (c7632 a b) * TCGen.eval a b TCGen.b = (c7633 a b) := rfl
theorem p33602 : (c7633 a b) * TCGen.eval a b TCGen.B = (c7632 a b) := tc_inv a b (p33601 a b)
theorem p33603 : (c7633 a b) * TCGen.eval a b TCGen.A = (c7634 a b) := rfl
theorem p33605 : (c7634 a b) * TCGen.eval a b TCGen.B = (c7635 a b) := rfl
theorem p33607 : (c7635 a b) * TCGen.eval a b TCGen.a = (c7636 a b) := rfl
theorem p33608 : (c7636 a b) * TCGen.eval a b TCGen.A = (c7635 a b) := tc_inv a b (p33607 a b)
theorem p33609 : (c7636 a b) * TCGen.eval a b TCGen.b = (c7637 a b) := rfl
theorem p33610 : (c7637 a b) * TCGen.eval a b TCGen.B = (c7636 a b) := tc_inv a b (p33609 a b)
theorem p33611 : (c7637 a b) * TCGen.eval a b TCGen.A = (c7638 a b) := rfl
theorem p33612 : (c7638 a b) * TCGen.eval a b TCGen.a = (c7637 a b) := tc_inv a b (p33611 a b)
theorem p33613 : (c7638 a b) * TCGen.eval a b TCGen.B = (c7483 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c293 a b)) (p776 a b)) (p778 a b)) (p33461 a b)) (p33597 a b)) (p33599 a b)) (p33601 a b)) (p33603 a b)) (p33605 a b)) (p33607 a b)) (p33609 a b)) (p33611 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c293 a b)) (p775 a b)) (p33009 a b)) (p33021 a b)) (p33144 a b)) rfl
theorem p33614 : (c7483 a b) * TCGen.eval a b TCGen.b = (c7638 a b) := tc_inv a b (p33613 a b)
theorem p33615 : (c7595 a b) * TCGen.eval a b TCGen.b = (c7639 a b) := rfl
theorem p33617 : (c7639 a b) * TCGen.eval a b TCGen.a = (c7640 a b) := rfl
theorem p33619 : (c7640 a b) * TCGen.eval a b TCGen.a = (c7641 a b) := rfl
theorem p33621 : (c7641 a b) * TCGen.eval a b TCGen.b = (c7525 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c294 a b)) (p33432 a b)) (p33128 a b)) (p32995 a b)) (p32993 a b)) (p33503 a b)) (p33615 a b)) (p33617 a b)) (p33619 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c294 a b)) (p33017 a b)) (p33443 a b)) (p33267 a b)) rfl
theorem p33622 : (c7525 a b) * TCGen.eval a b TCGen.B = (c7641 a b) := tc_inv a b (p33621 a b)
theorem p33623 : (c3468 a b) * TCGen.eval a b TCGen.a = (c7642 a b) := rfl
theorem p33624 : (c7642 a b) * TCGen.eval a b TCGen.A = (c3468 a b) := tc_inv a b (p33623 a b)
theorem p33625 : (c7642 a b) * TCGen.eval a b TCGen.a = (c7643 a b) := rfl
theorem p33626 : (c7643 a b) * TCGen.eval a b TCGen.A = (c7642 a b) := tc_inv a b (p33625 a b)
theorem p33627 : (c7643 a b) * TCGen.eval a b TCGen.B = (c7615 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c294 a b)) (p33432 a b)) (p33128 a b)) (p33130 a b)) (p33408 a b)) (p33519 a b)) (p11190 a b)) (p33623 a b)) (p33625 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c294 a b)) (p778 a b)) (p33461 a b)) (p33558 a b)) rfl
theorem p33628 : (c7615 a b) * TCGen.eval a b TCGen.b = (c7643 a b) := tc_inv a b (p33627 a b)
theorem p33629 : (c7605 a b) * TCGen.eval a b TCGen.A = (c7644 a b) := rfl
theorem p33630 : (c7644 a b) * TCGen.eval a b TCGen.a = (c7605 a b) := tc_inv a b (p33629 a b)
theorem p33631 : (c7644 a b) * TCGen.eval a b TCGen.a = (c7616 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c294 a b)) (p33432 a b)) (p33447 a b)) (p33521 a b)) (p33522 a b)) (p33529 a b)) (p33629 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c294 a b)) (p33432 a b)) (p33230 a b)) (p33228 a b)) (p33227 a b)) (p33563 a b)) rfl
theorem p33632 : (c7605 a b) = (c7616 a b) := tc_col a b rfl (p33630 a b) (p33631 a b)
theorem p33633 : (c7616 a b) = (c7605 a b) := tc_sym (p33632 a b)
theorem p33634 : (c7605 a b) = (c7616 a b) := tc_sym (p33633 a b)
theorem p33635 : (c7606 a b) = (c7617 a b) := tc_col a b (p33634 a b) (p33531 a b) (p33565 a b)
theorem p33636 : (c7617 a b) = (c7606 a b) := tc_sym (p33635 a b)
theorem p33637 : (c7605 a b) = (c7616 a b) := tc_sym (p33633 a b)
theorem p33638 : (c7605 a b) * TCGen.eval a b TCGen.b = (c7518 a b) := tc_cong a b (p33637 a b) (p33564 a b) rfl
theorem p33639 : (c7518 a b) * TCGen.eval a b TCGen.B = (c7605 a b) := tc_inv a b (p33638 a b)
theorem p33640 : (c7606 a b) = (c7617 a b) := tc_sym (p33636 a b)
theorem p33641 : (c7607 a b) = (c7618 a b) := tc_col a b (p33640 a b) (p33533 a b) (p33567 a b)
theorem p33642 : (c7618 a b) = (c7607 a b) := tc_sym (p33641 a b)
theorem p33643 : (c7607 a b) = (c7618 a b) := tc_sym (p33642 a b)
theorem p33644 : (c7607 a b) * TCGen.eval a b TCGen.B = (c7619 a b) := tc_cong a b (p33643 a b) (p33569 a b) rfl
theorem p33646 : (c7606 a b) * TCGen.eval a b TCGen.b = (c7645 a b) := rfl
theorem p33648 : (c7645 a b) * TCGen.eval a b TCGen.b = (c7646 a b) := rfl
theorem p33649 : (c7646 a b) * TCGen.eval a b TCGen.B = (c7645 a b) := tc_inv a b (p33648 a b)
theorem p33650 : (c7646 a b) * TCGen.eval a b TCGen.a = (c6269 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c294 a b)) (p33432 a b)) (p33447 a b)) (p33529 a b)) (p33531 a b)) (p33646 a b)) (p33648 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c294 a b)) (p33017 a b)) (p24812 a b)) (p24810 a b)) (p4035 a b)) (p24829 a b)) rfl
theorem p33651 : (c6269 a b) * TCGen.eval a b TCGen.A = (c7646 a b) := tc_inv a b (p33650 a b)
theorem p33656 : (c7464 a b) * TCGen.eval a b TCGen.a = (c7648 a b) := rfl
theorem p33657 : (c7648 a b) * TCGen.eval a b TCGen.A = (c7464 a b) := tc_inv a b (p33656 a b)
theorem p33658 : (c7648 a b) * TCGen.eval a b TCGen.a = (c7649 a b) := rfl
theorem p33659 : (c7649 a b) * TCGen.eval a b TCGen.A = (c7648 a b) := tc_inv a b (p33658 a b)
theorem p33660 : (c7649 a b) * TCGen.eval a b TCGen.B = (c7650 a b) := rfl
theorem p33661 : (c7650 a b) * TCGen.eval a b TCGen.b = (c7649 a b) := tc_inv a b (p33660 a b)
theorem p33662 : (c7650 a b) * TCGen.eval a b TCGen.a = (c7651 a b) := rfl
theorem p33663 : (c7651 a b) * TCGen.eval a b TCGen.A = (c7650 a b) := tc_inv a b (p33662 a b)
theorem p33664 : (c7651 a b) * TCGen.eval a b TCGen.a = (c7652 a b) := rfl
theorem p33665 : (c7652 a b) * TCGen.eval a b TCGen.A = (c7651 a b) := tc_inv a b (p33664 a b)
theorem p33666 : (c7652 a b) * TCGen.eval a b TCGen.a = (c7653 a b) := rfl
theorem p33667 : (c7653 a b) * TCGen.eval a b TCGen.A = (c7652 a b) := tc_inv a b (p33666 a b)
theorem p33668 : (c7653 a b) * TCGen.eval a b TCGen.B = (c7654 a b) := rfl
theorem p33669 : (c7654 a b) * TCGen.eval a b TCGen.b = (c7653 a b) := tc_inv a b (p33668 a b)
theorem p33670 : (c7654 a b) * TCGen.eval a b TCGen.a = (c7615 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c294 a b)) (p33432 a b)) (p33128 a b)) (p32996 a b)) (p33034 a b)) (p33086 a b)) (p33656 a b)) (p33658 a b)) (p33660 a b)) (p33662 a b)) (p33664 a b)) (p33666 a b)) (p33668 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c294 a b)) (p778 a b)) (p33461 a b)) (p33558 a b)) rfl
theorem p33671 : (c7615 a b) * TCGen.eval a b TCGen.A = (c7654 a b) := tc_inv a b (p33670 a b)
theorem p33672 : (c7459 a b) * TCGen.eval a b TCGen.A = (c7655 a b) := rfl
theorem p33673 : (c7655 a b) * TCGen.eval a b TCGen.a = (c7459 a b) := tc_inv a b (p33672 a b)
theorem p33674 : (c7458 a b) * TCGen.eval a b TCGen.b = (c7656 a b) := rfl
theorem p33676 : (c7656 a b) * TCGen.eval a b TCGen.A = (c7657 a b) := rfl
theorem p33677 : (c7657 a b) * TCGen.eval a b TCGen.a = (c7656 a b) := tc_inv a b (p33676 a b)
theorem p33678 : (c7656 a b) * TCGen.eval a b TCGen.a = (c7658 a b) := rfl
theorem p33680 : (c7658 a b) * TCGen.eval a b TCGen.b = (c7517 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c294 a b)) (p33432 a b)) (p33128 a b)) (p32995 a b)) (p33672 a b)) (p33673 a b)) (p32993 a b)) (p33674 a b)) (p33676 a b)) (p33677 a b)) (p33678 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c294 a b)) (p33432 a b)) (p33230 a b)) (p33228 a b)) (p33226 a b)) (p33225 a b)) rfl
theorem p33681 : (c7517 a b) * TCGen.eval a b TCGen.B = (c7658 a b) := tc_inv a b (p33680 a b)
theorem p33682 : (c7578 a b) * TCGen.eval a b TCGen.a = (c7659 a b) := rfl
theorem p33684 : (c7659 a b) * TCGen.eval a b TCGen.a = (c7660 a b) := rfl
theorem p33686 : (c7660 a b) * TCGen.eval a b TCGen.b = (c7661 a b) := rfl
theorem p33688 : (c7661 a b) * TCGen.eval a b TCGen.b = (c7662 a b) := rfl
theorem p33690 : (c7662 a b) * TCGen.eval a b TCGen.a = (c7663 a b) := rfl
theorem p33691 : (c7663 a b) * TCGen.eval a b TCGen.A = (c7662 a b) := tc_inv a b (p33690 a b)
theorem p33692 : (c7663 a b) * TCGen.eval a b TCGen.a = (c5239 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c294 a b)) (p33432 a b)) (p33128 a b)) (p32995 a b)) (p33407 a b)) (p33682 a b)) (p33684 a b)) (p33686 a b)) (p33688 a b)) (p33690 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c294 a b)) (p33017 a b)) (p24812 a b)) (p24810 a b)) (p31449 a b)) (p31454 a b)) (p31458 a b)) rfl
theorem p33693 : (c5239 a b) * TCGen.eval a b TCGen.A = (c7663 a b) := tc_inv a b (p33692 a b)
theorem p33694 : (c7579 a b) * TCGen.eval a b TCGen.B = (c7664 a b) := rfl
theorem p33696 : (c7664 a b) * TCGen.eval a b TCGen.A = (c7665 a b) := rfl
theorem p33697 : (c7665 a b) * TCGen.eval a b TCGen.a = (c7664 a b) := tc_inv a b (p33696 a b)
theorem p33698 : (c7664 a b) * TCGen.eval a b TCGen.a = (c7666 a b) := rfl
theorem p33700 : (c7666 a b) * TCGen.eval a b TCGen.B = (c7667 a b) := rfl
theorem p33701 : (c7667 a b) * TCGen.eval a b TCGen.b = (c7666 a b) := tc_inv a b (p33700 a b)
theorem p33702 : (c7667 a b) * TCGen.eval a b TCGen.A = (c7668 a b) := rfl
theorem p33703 : (c7668 a b) * TCGen.eval a b TCGen.a = (c7667 a b) := tc_inv a b (p33702 a b)
theorem p33704 : (c7668 a b) * TCGen.eval a b TCGen.a = (c7602 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c294 a b)) (p33432 a b)) (p33128 a b)) (p33130 a b)) (p33117 a b)) (p33116 a b)) (p33408 a b)) (p33694 a b)) (p33696 a b)) (p33697 a b)) (p33698 a b)) (p33700 a b)) (p33702 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c294 a b)) (p33432 a b)) (p33447 a b)) (p33521 a b)) rfl
theorem p33705 : (c7667 a b) = (c7602 a b) := tc_col a b rfl (p33703 a b) (p33704 a b)
theorem p33706 : (c7602 a b) = (c7667 a b) := tc_sym (p33705 a b)
theorem p33707 : (c7667 a b) = (c7602 a b) := tc_sym (p33706 a b)
theorem p33711 : (c7602 a b) = (c7667 a b) := tc_sym (p33707 a b)
theorem p33712 : (c7602 a b) * TCGen.eval a b TCGen.b = (c7666 a b) := tc_cong a b (p33711 a b) (p33701 a b) rfl
theorem p33714 : (c7581 a b) * TCGen.eval a b TCGen.a = (c7669 a b) := rfl
theorem p33716 : (c7669 a b) * TCGen.eval a b TCGen.a = (c7670 a b) := rfl
theorem p33718 : (c7670 a b) * TCGen.eval a b TCGen.B = (c7671 a b) := rfl
theorem p33720 : (c7671 a b) * TCGen.eval a b TCGen.B = (c7662 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c294 a b)) (p33432 a b)) (p33128 a b)) (p33130 a b)) (p33414 a b)) (p33714 a b)) (p33716 a b)) (p33718 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c294 a b)) (p778 a b)) (p33472 a b)) (p24810 a b)) (p31449 a b)) (p29364 a b)) (p19387 a b)) (p33693 a b)) (p33691 a b)) rfl
theorem p33722 : (c7585 a b) * TCGen.eval a b TCGen.B = (c7672 a b) := rfl
theorem p33724 : (c7672 a b) * TCGen.eval a b TCGen.a = (c7673 a b) := rfl
theorem p33726 : (c7673 a b) * TCGen.eval a b TCGen.b = (c7674 a b) := rfl
theorem p33728 : (c7674 a b) * TCGen.eval a b TCGen.a = (c7675 a b) := rfl
theorem p33730 : (c7675 a b) * TCGen.eval a b TCGen.B = (c7676 a b) := rfl
theorem p33731 : (c7676 a b) * TCGen.eval a b TCGen.b = (c7675 a b) := tc_inv a b (p33730 a b)
theorem p33732 : (c7676 a b) * TCGen.eval a b TCGen.a = (c7677 a b) := rfl
theorem p33733 : (c7677 a b) * TCGen.eval a b TCGen.A = (c7676 a b) := tc_inv a b (p33732 a b)
theorem p33734 : (c7677 a b) * TCGen.eval a b TCGen.b = (c7678 a b) := rfl
theorem p33735 : (c7678 a b) * TCGen.eval a b TCGen.B = (c7677 a b) := tc_inv a b (p33734 a b)
theorem p33736 : (c7678 a b) * TCGen.eval a b TCGen.a = (c7679 a b) := rfl
theorem p33737 : (c7679 a b) * TCGen.eval a b TCGen.A = (c7678 a b) := tc_inv a b (p33736 a b)
theorem p33738 : (c7679 a b) * TCGen.eval a b TCGen.B = (c7680 a b) := rfl
theorem p33739 : (c7680 a b) * TCGen.eval a b TCGen.b = (c7679 a b) := tc_inv a b (p33738 a b)
theorem p33740 : (c7680 a b) * TCGen.eval a b TCGen.a = (c7631 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c294 a b)) (p33432 a b)) (p33447 a b)) (p33449 a b)) (p33722 a b)) (p33724 a b)) (p33726 a b)) (p33728 a b)) (p33730 a b)) (p33732 a b)) (p33734 a b)) (p33736 a b)) (p33738 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c294 a b)) (p778 a b)) (p33461 a b)) (p33597 a b)) rfl
theorem p33741 : (c7631 a b) * TCGen.eval a b TCGen.A = (c7680 a b) := tc_inv a b (p33740 a b)
theorem p33742 : (c7666 a b) * TCGen.eval a b TCGen.a = (c7681 a b) := rfl
theorem p33744 : (c7681 a b) * TCGen.eval a b TCGen.b = (c7682 a b) := rfl
theorem p33746 : (c7682 a b) * TCGen.eval a b TCGen.A = (c7683 a b) := rfl
theorem p33748 : (c7683 a b) * TCGen.eval a b TCGen.b = (c6192 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c294 a b)) (p33432 a b)) (p33447 a b)) (p33521 a b)) (p33712 a b)) (p33742 a b)) (p33744 a b)) (p33746 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c294 a b)) (p33017 a b)) (p24813 a b)) (p24815 a b)) (p32963 a b)) (p32961 a b)) (p24617 a b)) (p24615 a b)) (p24613 a b)) rfl
theorem p33749 : (c6192 a b) * TCGen.eval a b TCGen.B = (c7683 a b) := tc_inv a b (p33748 a b)
theorem p33760 : (c1538 a b) * TCGen.eval a b TCGen.b = (c7688 a b) := rfl
theorem p33761 : (c7688 a b) * TCGen.eval a b TCGen.B = (c1538 a b) := tc_inv a b (p33760 a b)
theorem p33762 : (c7688 a b) * TCGen.eval a b TCGen.b = (c7689 a b) := rfl
theorem p33764 : (c7689 a b) * TCGen.eval a b TCGen.b = (c7690 a b) := rfl
theorem p33766 : (c7690 a b) * TCGen.eval a b TCGen.a = (c7691 a b) := rfl
theorem p33768 : (c7691 a b) * TCGen.eval a b TCGen.b = (c7692 a b) := rfl
theorem p33770 : (c7692 a b) * TCGen.eval a b TCGen.b = (c7631 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c294 a b)) (p33432 a b)) (p33447 a b)) (p33529 a b)) (p33638 a b)) (p33459 a b)) (p33760 a b)) (p33762 a b)) (p33764 a b)) (p33766 a b)) (p33768 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c294 a b)) (p33017 a b)) (p24812 a b)) (p33471 a b)) (p33461 a b)) (p33597 a b)) rfl
theorem p33771 : (c7631 a b) * TCGen.eval a b TCGen.B = (c7692 a b) := tc_inv a b (p33770 a b)
theorem p33772 : (c7672 a b) * TCGen.eval a b TCGen.B = (c7693 a b) := rfl
theorem p33774 : (c7693 a b) * TCGen.eval a b TCGen.B = (c7694 a b) := rfl
theorem p33776 : (c7694 a b) * TCGen.eval a b TCGen.a = (c7695 a b) := rfl
theorem p33778 : (c7695 a b) * TCGen.eval a b TCGen.B = (c7696 a b) := rfl
theorem p33780 : (c7696 a b) * TCGen.eval a b TCGen.B = (c7697 a b) := rfl
theorem p33781 : (c7697 a b) * TCGen.eval a b TCGen.b = (c7696 a b) := tc_inv a b (p33780 a b)
theorem p33782 : (c7697 a b) * TCGen.eval a b TCGen.B = (c7526 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c294 a b)) (p33432 a b)) (p33230 a b)) (p33639 a b)) (p33530 a b)) (p33449 a b)) (p33722 a b)) (p33772 a b)) (p33774 a b)) (p33776 a b)) (p33778 a b)) (p33780 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c294 a b)) (p778 a b)) (p33472 a b)) (p24811 a b)) (p33443 a b)) rfl
theorem p33783 : (c7526 a b) * TCGen.eval a b TCGen.b = (c7697 a b) := tc_inv a b (p33782 a b)
theorem p33784 : (c1537 a b) * TCGen.eval a b TCGen.B = (c7698 a b) := rfl
theorem p33785 : (c7698 a b) * TCGen.eval a b TCGen.b = (c1537 a b) := tc_inv a b (p33784 a b)
theorem p33787 : (c7561 a b) * TCGen.eval a b TCGen.B = (c7699 a b) := rfl
theorem p33788 : (c7699 a b) * TCGen.eval a b TCGen.b = (c7561 a b) := tc_inv a b (p33787 a b)
theorem p33796 : (c295 a b) = (c7098 a b) := tc_rel a b [TCGen.a, TCGen.a, TCGen.a, TCGen.a] [TCGen.a] (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c295 a b)) (p780 a b)) (p22500 a b)) (p28286 a b)) (p28288 a b)) rfl
theorem p33797 : (c7098 a b) = (c295 a b) := tc_sym (p33796 a b)
theorem p33798 : (c295 a b) = (c7098 a b) := tc_sym (p33797 a b)
theorem p33799 : (c7589 a b) = (c7097 a b) := tc_col a b (p33798 a b) (p33461 a b) (p28289 a b)
theorem p33800 : (c7097 a b) = (c7589 a b) := tc_sym (p33799 a b)
theorem p33801 : (c7589 a b) = (c7097 a b) := tc_sym (p33800 a b)
theorem p33802 : (c295 a b) = (c7098 a b) := tc_sym (p33797 a b)
theorem p33803 : (c6261 a b) = (c7099 a b) := tc_col a b (p33802 a b) (p33472 a b) (p28290 a b)
theorem p33804 : (c7099 a b) = (c6261 a b) := tc_sym (p33803 a b)
theorem p33805 : (c7097 a b) = (c7589 a b) := tc_sym (p33801 a b)
theorem p33806 : (c7097 a b) * TCGen.eval a b TCGen.a = (c295 a b) := tc_cong a b (p33805 a b) (p33462 a b) rfl
theorem p33807 : (c295 a b) * TCGen.eval a b TCGen.A = (c7097 a b) := tc_inv a b (p33806 a b)
theorem p33808 : (c7097 a b) = (c7589 a b) := tc_sym (p33801 a b)
theorem p33809 : (c5677 a b) = (c7615 a b) := tc_col a b (p33808 a b) (p28287 a b) (p33558 a b)
theorem p33810 : (c7615 a b) = (c5677 a b) := tc_sym (p33809 a b)
theorem p33811 : (c7097 a b) = (c7589 a b) := tc_sym (p33801 a b)
theorem p33812 : (c7103 a b) = (c7613 a b) := tc_col a b (p33811 a b) (p28314 a b) (p33561 a b)
theorem p33813 : (c7613 a b) = (c7103 a b) := tc_sym (p33812 a b)
theorem p33814 : (c7097 a b) = (c7589 a b) := tc_sym (p33801 a b)
theorem p33815 : (c7097 a b) * TCGen.eval a b TCGen.B = (c7631 a b) := tc_cong a b (p33814 a b) (p33597 a b) rfl
theorem p33817 : (c6261 a b) = (c7099 a b) := tc_sym (p33804 a b)
theorem p33818 : (c7590 a b) = (c5961 a b) := tc_col a b (p33817 a b) (p33489 a b) (p31461 a b)
theorem p33819 : (c5961 a b) = (c7590 a b) := tc_sym (p33818 a b)
theorem p33820 : (c7590 a b) = (c5961 a b) := tc_sym (p33819 a b)
theorem p33821 : (c5677 a b) = (c7615 a b) := tc_sym (p33810 a b)
theorem p33822 : (c296 a b) = (c7654 a b) := tc_col a b (p33821 a b) (p22501 a b) (p33671 a b)
theorem p33823 : (c7654 a b) = (c296 a b) := tc_sym (p33822 a b)
theorem p33824 : (c5677 a b) = (c7615 a b) := tc_sym (p33810 a b)
theorem p33825 : (c5678 a b) = (c7643 a b) := tc_col a b (p33824 a b) (p22502 a b) (p33628 a b)
theorem p33826 : (c7643 a b) = (c5678 a b) := tc_sym (p33825 a b)
theorem p33827 : (c7103 a b) = (c7613 a b) := tc_sym (p33813 a b)
theorem p33828 : (c7104 a b) = (c7623 a b) := tc_col a b (p33827 a b) (p28316 a b) (p33579 a b)
theorem p33829 : (c7623 a b) = (c7104 a b) := tc_sym (p33828 a b)
theorem p33830 : (c7103 a b) = (c7613 a b) := tc_sym (p33813 a b)
theorem p33831 : (c7103 a b) * TCGen.eval a b TCGen.A = (c1537 a b) := tc_cong a b (p33830 a b) (p33548 a b) rfl
theorem p33832 : (c1537 a b) * TCGen.eval a b TCGen.a = (c7103 a b) := tc_inv a b (p33831 a b)
theorem p33836 : (c5961 a b) = (c7590 a b) := tc_sym (p33820 a b)
theorem p33837 : (c5961 a b) * TCGen.eval a b TCGen.A = (c6261 a b) := tc_cong a b (p33836 a b) (p33490 a b) rfl
theorem p33838 : (c6261 a b) * TCGen.eval a b TCGen.a = (c5961 a b) := tc_inv a b (p33837 a b)
theorem p33839 : (c5961 a b) = (c7590 a b) := tc_sym (p33820 a b)
theorem p33840 : (c5960 a b) = (c7591 a b) := tc_col a b (p33839 a b) (p23915 a b) (p33491 a b)
theorem p33841 : (c7591 a b) = (c5960 a b) := tc_sym (p33840 a b)
theorem p33842 : (c5961 a b) = (c7590 a b) := tc_sym (p33820 a b)
theorem p33843 : (c5961 a b) * TCGen.eval a b TCGen.B = (c7593 a b) := tc_cong a b (p33842 a b) (p33497 a b) rfl
theorem p33845 : (c296 a b) = (c7654 a b) := tc_sym (p33823 a b)
theorem p33846 : (c3358 a b) = (c7653 a b) := tc_col a b (p33845 a b) (p10844 a b) (p33669 a b)
theorem p33847 : (c7653 a b) = (c3358 a b) := tc_sym (p33846 a b)
theorem p33848 : (c5678 a b) = (c7643 a b) := tc_sym (p33826 a b)
theorem p33849 : (c7105 a b) = (c7642 a b) := tc_col a b (p33848 a b) (p28394 a b) (p33626 a b)
theorem p33850 : (c7642 a b) = (c7105 a b) := tc_sym (p33849 a b)
theorem p33851 : (c7104 a b) = (c7623 a b) := tc_sym (p33829 a b)
theorem p33852 : (c7280 a b) = (c7624 a b) := tc_col a b (p33851 a b) (p31591 a b) (p33581 a b)
theorem p33853 : (c7624 a b) = (c7280 a b) := tc_sym (p33852 a b)
theorem p33854 : (c5960 a b) = (c7591 a b) := tc_sym (p33841 a b)
theorem p33855 : (c5960 a b) * TCGen.eval a b TCGen.b = (c7592 a b) := tc_cong a b (p33854 a b) (p33493 a b) rfl
theorem p33856 : (c7592 a b) * TCGen.eval a b TCGen.B = (c5960 a b) := tc_inv a b (p33855 a b)
theorem p33857 : (c3358 a b) = (c7653 a b) := tc_sym (p33847 a b)
theorem p33858 : (c3576 a b) = (c7652 a b) := tc_col a b (p33857 a b) (p11544 a b) (p33667 a b)
theorem p33859 : (c7652 a b) = (c3576 a b) := tc_sym (p33858 a b)
theorem p33860 : (c7105 a b) = (c7642 a b) := tc_sym (p33850 a b)
theorem p33861 : (c7105 a b) * TCGen.eval a b TCGen.A = (c3468 a b) := tc_cong a b (p33860 a b) (p33624 a b) rfl
theorem p33862 : (c3468 a b) * TCGen.eval a b TCGen.a = (c7105 a b) := tc_inv a b (p33861 a b)
theorem p33863 : (c7280 a b) = (c7624 a b) := tc_sym (p33853 a b)
theorem p33864 : (c7280 a b) * TCGen.eval a b TCGen.A = (c7625 a b) := tc_cong a b (p33863 a b) (p33583 a b) rfl
theorem p33865 : (c7625 a b) * TCGen.eval a b TCGen.a = (c7280 a b) := tc_inv a b (p33864 a b)
theorem p33866 : (c3576 a b) = (c7652 a b) := tc_sym (p33859 a b)
theorem p33867 : (c5685 a b) = (c7651 a b) := tc_col a b (p33866 a b) (p22579 a b) (p33665 a b)
theorem p33868 : (c7651 a b) = (c5685 a b) := tc_sym (p33867 a b)
theorem p33869 : (c5685 a b) = (c7651 a b) := tc_sym (p33868 a b)
theorem p33870 : (c5716 a b) = (c7650 a b) := tc_col a b (p33869 a b) (p22866 a b) (p33663 a b)
theorem p33871 : (c7650 a b) = (c5716 a b) := tc_sym (p33870 a b)
theorem p33872 : (c5716 a b) = (c7650 a b) := tc_sym (p33871 a b)
theorem p33873 : (c5716 a b) * TCGen.eval a b TCGen.b = (c7649 a b) := tc_cong a b (p33872 a b) (p33661 a b) rfl
theorem p33875 : (c5687 a b) * TCGen.eval a b TCGen.b = (c7561 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c295 a b)) (p780 a b)) (p10844 a b)) (p22122 a b)) (p3634 a b)) (p11442 a b)) (p22690 a b)) (p22686 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c295 a b)) (p779 a b)) (p33017 a b)) (p33443 a b)) (p33445 a b)) rfl
theorem p33876 : (c5687 a b) = (c7699 a b) := tc_col_i a b (p33875 a b) (p33787 a b) rfl
theorem p33877 : (c7699 a b) = (c5687 a b) := tc_sym (p33876 a b)
theorem p33878 : (c5687 a b) = (c7699 a b) := tc_sym (p33877 a b)
theorem p33879 : (c5687 a b) * TCGen.eval a b TCGen.b = (c7561 a b) := tc_cong a b (p33878 a b) (p33788 a b) rfl
theorem p33880 : (c7561 a b) * TCGen.eval a b TCGen.B = (c5687 a b) := tc_inv a b (p33879 a b)
theorem p33881 : (c5687 a b) * TCGen.eval a b TCGen.B = (c7697 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c295 a b)) (p780 a b)) (p782 a b)) (p22134 a b)) (p3634 a b)) (p22108 a b)) (p22624 a b)) (p22686 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c295 a b)) (p33472 a b)) (p24811 a b)) (p33443 a b)) (p33783 a b)) rfl
theorem p33882 : (c5687 a b) = (c7696 a b) := tc_col_i a b (p33881 a b) (p33781 a b) rfl
theorem p33883 : (c7696 a b) = (c5687 a b) := tc_sym (p33882 a b)
theorem p33887 : (c5687 a b) = (c7696 a b) := tc_sym (p33883 a b)
theorem p33888 : (c5687 a b) * TCGen.eval a b TCGen.B = (c7697 a b) := tc_cong a b (p33887 a b) (p33780 a b) rfl
theorem p33889 : (c7697 a b) * TCGen.eval a b TCGen.b = (c5687 a b) := tc_inv a b (p33888 a b)
theorem p33900 : (c7632 a b) * TCGen.eval a b TCGen.a = (c7702 a b) := rfl
theorem p33901 : (c7702 a b) * TCGen.eval a b TCGen.A = (c7632 a b) := tc_inv a b (p33900 a b)
theorem p33902 : (c7702 a b) * TCGen.eval a b TCGen.a = (c7703 a b) := rfl
theorem p33903 : (c7703 a b) * TCGen.eval a b TCGen.A = (c7702 a b) := tc_inv a b (p33902 a b)
theorem p33904 : (c7703 a b) * TCGen.eval a b TCGen.B = (c7704 a b) := rfl
theorem p33905 : (c7704 a b) * TCGen.eval a b TCGen.b = (c7703 a b) := tc_inv a b (p33904 a b)
theorem p33906 : (c7704 a b) * TCGen.eval a b TCGen.a = (c7705 a b) := rfl
theorem p33907 : (c7705 a b) * TCGen.eval a b TCGen.A = (c7704 a b) := tc_inv a b (p33906 a b)
theorem p33908 : (c7705 a b) * TCGen.eval a b TCGen.a = (c5959 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c295 a b)) (p780 a b)) (p22500 a b)) (p28286 a b)) (p33815 a b)) (p33599 a b)) (p33900 a b)) (p33902 a b)) (p33904 a b)) (p33906 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c295 a b)) (p33472 a b)) (p24810 a b)) (p31449 a b)) (p23917 a b)) (p23915 a b)) (p23913 a b)) rfl
theorem p33909 : (c5959 a b) * TCGen.eval a b TCGen.A = (c7705 a b) := tc_inv a b (p33908 a b)
theorem p33910 : (c3677 a b) * TCGen.eval a b TCGen.b = (c7706 a b) := rfl
theorem p33911 : (c7706 a b) * TCGen.eval a b TCGen.B = (c3677 a b) := tc_inv a b (p33910 a b)
theorem p33912 : (c7706 a b) * TCGen.eval a b TCGen.a = (c7707 a b) := rfl
theorem p33914 : (c7707 a b) * TCGen.eval a b TCGen.a = (c7708 a b) := rfl
theorem p33915 : (c7708 a b) * TCGen.eval a b TCGen.A = (c7707 a b) := tc_inv a b (p33914 a b)
theorem p33916 : (c7708 a b) * TCGen.eval a b TCGen.b = (c7641 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c295 a b)) (p780 a b)) (p22500 a b)) (p22502 a b)) (p22504 a b)) (p29571 a b)) (p11098 a b)) (p29603 a b)) (p33910 a b)) (p33912 a b)) (p33914 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c295 a b)) (p779 a b)) (p33017 a b)) (p33443 a b)) (p33267 a b)) (p33622 a b)) rfl
theorem p33917 : (c7641 a b) * TCGen.eval a b TCGen.B = (c7708 a b) := tc_inv a b (p33916 a b)
theorem p33918 : (c6474 a b) * TCGen.eval a b TCGen.A = (c7709 a b) := rfl
theorem p33919 : (c7709 a b) * TCGen.eval a b TCGen.a = (c6474 a b) := tc_inv a b (p33918 a b)
theorem p33920 : (c7709 a b) * TCGen.eval a b TCGen.a = (c6856 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c295 a b)) (p780 a b)) (p22500 a b)) (p22508 a b)) (p29583 a b)) (p29584 a b)) (p29580 a b)) (p26043 a b)) (p33918 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c295 a b)) (p780 a b)) (p10844 a b)) (p11544 a b)) (p22579 a b)) (p22580 a b)) (p11542 a b)) (p27533 a b)) rfl
theorem p33921 : (c6474 a b) = (c6856 a b) := tc_col a b rfl (p33919 a b) (p33920 a b)
theorem p33922 : (c6856 a b) = (c6474 a b) := tc_sym (p33921 a b)
theorem p33923 : (c6474 a b) = (c6856 a b) := tc_sym (p33922 a b)
theorem p33924 : (c6475 a b) = (c3575 a b) := tc_col a b (p33923 a b) (p26045 a b) (p27532 a b)
theorem p33925 : (c3575 a b) = (c6475 a b) := tc_sym (p33924 a b)
theorem p33926 : (c6475 a b) = (c3575 a b) := tc_sym (p33925 a b)
theorem p33927 : (c6474 a b) = (c6856 a b) := tc_sym (p33922 a b)
theorem p33928 : (c6473 a b) = (c6448 a b) := tc_col a b (p33927 a b) (p26044 a b) (p32085 a b)
theorem p33929 : (c6448 a b) = (c6473 a b) := tc_sym (p33928 a b)
theorem p33930 : (c6473 a b) = (c6448 a b) := tc_sym (p33929 a b)
theorem p33931 : (c3575 a b) = (c6475 a b) := tc_sym (p33926 a b)
theorem p33932 : (c3574 a b) = (c3622 a b) := tc_col a b (p33931 a b) (p11540 a b) (p29284 a b)
theorem p33933 : (c3622 a b) = (c3574 a b) := tc_sym (p33932 a b)
theorem p33934 : (c3575 a b) = (c6475 a b) := tc_sym (p33926 a b)
theorem p33935 : (c3575 a b) * TCGen.eval a b TCGen.A = (c6474 a b) := tc_cong a b (p33934 a b) (p26046 a b) rfl
theorem p33936 : (c6474 a b) * TCGen.eval a b TCGen.a = (c3575 a b) := tc_inv a b (p33935 a b)
theorem p33937 : (c6448 a b) = (c6473 a b) := tc_sym (p33930 a b)
theorem p33938 : (c6415 a b) = (c7131 a b) := tc_col a b (p33937 a b) (p25897 a b) (p29672 a b)
theorem p33939 : (c7131 a b) = (c6415 a b) := tc_sym (p33938 a b)
theorem p33940 : (c6448 a b) = (c6473 a b) := tc_sym (p33930 a b)
theorem p33941 : (c6448 a b) * TCGen.eval a b TCGen.A = (c5680 a b) := tc_cong a b (p33940 a b) (p29581 a b) rfl
theorem p33942 : (c5680 a b) * TCGen.eval a b TCGen.a = (c6448 a b) := tc_inv a b (p33941 a b)
theorem p33943 : (c6448 a b) = (c6473 a b) := tc_sym (p33930 a b)
theorem p33944 : (c6448 a b) * TCGen.eval a b TCGen.B = (c6474 a b) := tc_cong a b (p33943 a b) (p26043 a b) rfl
theorem p33945 : (c6474 a b) * TCGen.eval a b TCGen.b = (c6448 a b) := tc_inv a b (p33944 a b)
theorem p33946 : (c3574 a b) = (c3622 a b) := tc_sym (p33933 a b)
theorem p33947 : (c3574 a b) * TCGen.eval a b TCGen.a = (c3397 a b) := tc_cong a b (p33946 a b) (p11764 a b) rfl
theorem p33948 : (c3397 a b) * TCGen.eval a b TCGen.A = (c3574 a b) := tc_inv a b (p33947 a b)
theorem p33949 : (c3574 a b) = (c3622 a b) := tc_sym (p33933 a b)
theorem p33950 : (c6888 a b) = (c3692 a b) := tc_col a b (p33949 a b) (p27641 a b) (p22420 a b)
theorem p33951 : (c3692 a b) = (c6888 a b) := tc_sym (p33950 a b)
theorem p33952 : (c6888 a b) = (c3692 a b) := tc_sym (p33951 a b)
theorem p33953 : (c3574 a b) = (c3622 a b) := tc_sym (p33933 a b)
theorem p33954 : (c3573 a b) = (c3623 a b) := tc_col a b (p33953 a b) (p11538 a b) (p11765 a b)
theorem p33955 : (c3623 a b) = (c3573 a b) := tc_sym (p33954 a b)
theorem p33956 : (c6415 a b) = (c7131 a b) := tc_sym (p33939 a b)
theorem p33957 : (c5636 a b) = (c7132 a b) := tc_col a b (p33956 a b) (p29978 a b) (p29674 a b)
theorem p33958 : (c7132 a b) = (c5636 a b) := tc_sym (p33957 a b)
theorem p33959 : (c3692 a b) = (c6888 a b) := tc_sym (p33952 a b)
theorem p33960 : (c3691 a b) = (c6889 a b) := tc_col a b (p33959 a b) (p12245 a b) (p27643 a b)
theorem p33961 : (c6889 a b) = (c3691 a b) := tc_sym (p33960 a b)
theorem p33962 : (c3692 a b) = (c6888 a b) := tc_sym (p33952 a b)
theorem p33963 : (c3692 a b) * TCGen.eval a b TCGen.B = (c3574 a b) := tc_cong a b (p33962 a b) (p27642 a b) rfl
theorem p33964 : (c3574 a b) * TCGen.eval a b TCGen.b = (c3692 a b) := tc_inv a b (p33963 a b)
theorem p33965 : (c3573 a b) = (c3623 a b) := tc_sym (p33955 a b)
theorem p33966 : (c3573 a b) * TCGen.eval a b TCGen.a = (c3357 a b) := tc_cong a b (p33965 a b) (p28885 a b) rfl
theorem p33967 : (c3357 a b) * TCGen.eval a b TCGen.A = (c3573 a b) := tc_inv a b (p33966 a b)
theorem p33968 : (c3573 a b) = (c3623 a b) := tc_sym (p33955 a b)
theorem p33969 : (c3572 a b) = (c1248 a b) := tc_col a b (p33968 a b) (p11536 a b) (p29379 a b)
theorem p33970 : (c1248 a b) = (c3572 a b) := tc_sym (p33969 a b)
theorem p33971 : (c3572 a b) = (c1248 a b) := tc_sym (p33970 a b)
theorem p33972 : (c3573 a b) = (c3623 a b) := tc_sym (p33955 a b)
theorem p33973 : (c3573 a b) * TCGen.eval a b TCGen.B = (c3739 a b) := tc_cong a b (p33972 a b) (p32470 a b) rfl
theorem p33974 : (c3739 a b) * TCGen.eval a b TCGen.b = (c3573 a b) := tc_inv a b (p33973 a b)
theorem p33975 : (c5636 a b) = (c7132 a b) := tc_sym (p33958 a b)
theorem p33976 : (c6537 a b) = (c7133 a b) := tc_col a b (p33975 a b) (p29971 a b) (p29676 a b)
theorem p33977 : (c7133 a b) = (c6537 a b) := tc_sym (p33976 a b)
theorem p33978 : (c3691 a b) = (c6889 a b) := tc_sym (p33961 a b)
theorem p33979 : (c3690 a b) = (c6890 a b) := tc_col a b (p33978 a b) (p12243 a b) (p27645 a b)
theorem p33980 : (c6890 a b) = (c3690 a b) := tc_sym (p33979 a b)
theorem p33981 : (c1248 a b) = (c3572 a b) := tc_sym (p33971 a b)
theorem p33982 : (c1248 a b) * TCGen.eval a b TCGen.a = (c3573 a b) := tc_cong a b (p33981 a b) (p11535 a b) rfl
theorem p33983 : (c3573 a b) * TCGen.eval a b TCGen.A = (c1248 a b) := tc_inv a b (p33982 a b)
theorem p33984 : (c1248 a b) = (c3572 a b) := tc_sym (p33971 a b)
theorem p33985 : (c661 a b) = (c3571 a b) := tc_col a b (p33984 a b) (p19229 a b) (p11534 a b)
theorem p33986 : (c3571 a b) = (c661 a b) := tc_sym (p33985 a b)
theorem p33987 : (c6537 a b) = (c7133 a b) := tc_sym (p33977 a b)
theorem p33988 : (c6538 a b) = (c5238 a b) := tc_col a b (p33987 a b) (p26233 a b) (p29678 a b)
theorem p33989 : (c5238 a b) = (c6538 a b) := tc_sym (p33988 a b)
theorem p33990 : (c6538 a b) = (c5238 a b) := tc_sym (p33989 a b)
theorem p33991 : (c3690 a b) = (c6890 a b) := tc_sym (p33980 a b)
theorem p33992 : (c3690 a b) * TCGen.eval a b TCGen.a = (c6891 a b) := tc_cong a b (p33991 a b) (p27647 a b) rfl
theorem p33993 : (c6891 a b) * TCGen.eval a b TCGen.A = (c3690 a b) := tc_inv a b (p33992 a b)
theorem p33994 : (c661 a b) = (c3571 a b) := tc_sym (p33986 a b)
theorem p33995 : (c662 a b) = (c3570 a b) := tc_col a b (p33994 a b) (p1974 a b) (p11532 a b)
theorem p33996 : (c3570 a b) = (c662 a b) := tc_sym (p33995 a b)
theorem p33997 : (c5238 a b) = (c6538 a b) := tc_sym (p33990 a b)
theorem p33998 : (c5238 a b) * TCGen.eval a b TCGen.A = (c6537 a b) := tc_cong a b (p33997 a b) (p26234 a b) rfl
theorem p34000 : (c5238 a b) = (c6538 a b) := tc_sym (p33990 a b)
theorem p34001 : (c5239 a b) = (c6539 a b) := tc_col a b (p34000 a b) (p19387 a b) (p26235 a b)
theorem p34002 : (c6539 a b) = (c5239 a b) := tc_sym (p34001 a b)
theorem p34003 : (c5238 a b) = (c6538 a b) := tc_sym (p33990 a b)
theorem p34004 : (c5962 a b) = (c6547 a b) := tc_col a b (p34003 a b) (p29363 a b) (p26263 a b)
theorem p34005 : (c6547 a b) = (c5962 a b) := tc_sym (p34004 a b)
theorem p34006 : (c662 a b) = (c3570 a b) := tc_sym (p33996 a b)
theorem p34007 : (c773 a b) = (c3569 a b) := tc_col a b (p34006 a b) (p2282 a b) (p11530 a b)
theorem p34008 : (c3569 a b) = (c773 a b) := tc_sym (p34007 a b)
theorem p34009 : (c5239 a b) = (c6539 a b) := tc_sym (p34002 a b)
theorem p34010 : (c6948 a b) = (c6540 a b) := tc_col a b (p34009 a b) (p31457 a b) (p26237 a b)
theorem p34011 : (c6540 a b) = (c6948 a b) := tc_sym (p34010 a b)
theorem p34012 : (c6948 a b) = (c6540 a b) := tc_sym (p34011 a b)
theorem p34013 : (c5962 a b) = (c6547 a b) := tc_sym (p34005 a b)
theorem p34014 : (c6948 a b) = (c6548 a b) := tc_col a b (p34013 a b) (p31454 a b) (p26265 a b)
theorem p34015 : (c6540 a b) = (c6948 a b) := tc_sym (p34012 a b)
theorem p34016 : (c6540 a b) = (c6548 a b) := tc_trans (p34015 a b) (p34014 a b)
theorem p34017 : (c6548 a b) = (c6540 a b) := tc_sym (p34016 a b)
theorem p34018 : (c773 a b) = (c3569 a b) := tc_sym (p34008 a b)
theorem p34019 : (c4150 a b) = (c3652 a b) := tc_col a b (p34018 a b) (p14322 a b) (p12142 a b)
theorem p34020 : (c3652 a b) = (c4150 a b) := tc_sym (p34019 a b)
theorem p34021 : (c4150 a b) = (c3652 a b) := tc_sym (p34020 a b)
theorem p34022 : (c773 a b) = (c3569 a b) := tc_sym (p34008 a b)
theorem p34023 : (c772 a b) = (c3568 a b) := tc_col a b (p34022 a b) (p2280 a b) (p11528 a b)
theorem p34024 : (c3568 a b) = (c772 a b) := tc_sym (p34023 a b)
theorem p34025 : (c6540 a b) = (c6948 a b) := tc_sym (p34012 a b)
theorem p34026 : (c6541 a b) = (c5452 a b) := tc_col a b (p34025 a b) (p26239 a b) (p27831 a b)
theorem p34027 : (c5452 a b) = (c6541 a b) := tc_sym (p34026 a b)
theorem p34028 : (c6541 a b) = (c5452 a b) := tc_sym (p34027 a b)
theorem p34029 : (c6540 a b) = (c6948 a b) := tc_sym (p34012 a b)
theorem p34030 : (c6540 a b) * TCGen.eval a b TCGen.b = (c5962 a b) := tc_cong a b (p34029 a b) (p31455 a b) rfl
theorem p34031 : (c5962 a b) * TCGen.eval a b TCGen.B = (c6540 a b) := tc_inv a b (p34030 a b)
theorem p34032 : (c6540 a b) = (c6948 a b) := tc_sym (p34012 a b)
theorem p34033 : (c6540 a b) * TCGen.eval a b TCGen.B = (c5239 a b) := tc_cong a b (p34032 a b) (p31458 a b) rfl
theorem p34035 : (c6540 a b) = (c6548 a b) := tc_sym (p34017 a b)
theorem p34036 : (c6541 a b) = (c6549 a b) := tc_col a b (p34035 a b) (p26239 a b) (p26267 a b)
theorem p34037 : (c5452 a b) = (c6541 a b) := tc_sym (p34028 a b)
theorem p34038 : (c5452 a b) = (c6549 a b) := tc_trans (p34037 a b) (p34036 a b)
theorem p34039 : (c6549 a b) = (c5452 a b) := tc_sym (p34038 a b)
theorem p34040 : (c3652 a b) = (c4150 a b) := tc_sym (p34021 a b)
theorem p34041 : (c3653 a b) = (c4151 a b) := tc_col a b (p34040 a b) (p12144 a b) (p14216 a b)
theorem p34042 : (c4151 a b) = (c3653 a b) := tc_sym (p34041 a b)
theorem p34043 : (c3652 a b) = (c4150 a b) := tc_sym (p34021 a b)
theorem p34044 : (c3652 a b) * TCGen.eval a b TCGen.A = (c773 a b) := tc_cong a b (p34043 a b) (p14321 a b) rfl
theorem p34045 : (c773 a b) * TCGen.eval a b TCGen.a = (c3652 a b) := tc_inv a b (p34044 a b)
theorem p34046 : (c3652 a b) = (c4150 a b) := tc_sym (p34021 a b)
theorem p34047 : (c3652 a b) * TCGen.eval a b TCGen.b = (c4182 a b) := tc_cong a b (p34046 a b) (p14332 a b) rfl
theorem p34048 : (c4182 a b) * TCGen.eval a b TCGen.B = (c3652 a b) := tc_inv a b (p34047 a b)
theorem p34049 : (c3652 a b) = (c4150 a b) := tc_sym (p34021 a b)
theorem p34050 : (c3652 a b) * TCGen.eval a b TCGen.B = (c4186 a b) := tc_cong a b (p34049 a b) (p14342 a b) rfl
theorem p34051 : (c4186 a b) * TCGen.eval a b TCGen.b = (c3652 a b) := tc_inv a b (p34050 a b)
theorem p34052 : (c772 a b) = (c3568 a b) := tc_sym (p34024 a b)
theorem p34053 : (c771 a b) = (c3615 a b) := tc_col a b (p34052 a b) (p2278 a b) (p11748 a b)
theorem p34054 : (c3615 a b) = (c771 a b) := tc_sym (p34053 a b)
theorem p34055 : (c772 a b) = (c3568 a b) := tc_sym (p34024 a b)
theorem p34056 : (c772 a b) * TCGen.eval a b TCGen.b = (c1200 a b) := tc_cong a b (p34055 a b) (p11526 a b) rfl
theorem p34057 : (c1200 a b) * TCGen.eval a b TCGen.B = (c772 a b) := tc_inv a b (p34056 a b)
theorem p34058 : (c772 a b) = (c3568 a b) := tc_sym (p34024 a b)
theorem p34059 : (c772 a b) * TCGen.eval a b TCGen.B = (c3631 a b) := tc_cong a b (p34058 a b) (p11786 a b) rfl
theorem p34060 : (c3631 a b) * TCGen.eval a b TCGen.b = (c772 a b) := tc_inv a b (p34059 a b)
theorem p34061 : (c5452 a b) = (c6541 a b) := tc_sym (p34028 a b)
theorem p34062 : (c5452 a b) * TCGen.eval a b TCGen.a = (c6542 a b) := tc_cong a b (p34061 a b) (p26241 a b) rfl
theorem p34063 : (c6542 a b) * TCGen.eval a b TCGen.A = (c5452 a b) := tc_inv a b (p34062 a b)
theorem p34064 : (c5452 a b) = (c6541 a b) := tc_sym (p34028 a b)
theorem p34065 : (c5452 a b) * TCGen.eval a b TCGen.A = (c6540 a b) := tc_cong a b (p34064 a b) (p26240 a b) rfl
theorem p34066 : (c6540 a b) * TCGen.eval a b TCGen.a = (c5452 a b) := tc_inv a b (p34065 a b)
theorem p34067 : (c5452 a b) = (c6549 a b) := tc_sym (p34039 a b)
theorem p34068 : (c6542 a b) = (c6550 a b) := tc_col a b (p34067 a b) (p34062 a b) (p26269 a b)
theorem p34069 : (c6550 a b) = (c6542 a b) := tc_sym (p34068 a b)
theorem p34073 : (c3653 a b) = (c4151 a b) := tc_sym (p34042 a b)
theorem p34074 : (c3654 a b) = (c4159 a b) := tc_col a b (p34073 a b) (p12146 a b) (p14327 a b)
theorem p34075 : (c4159 a b) = (c3654 a b) := tc_sym (p34074 a b)
theorem p34076 : (c771 a b) = (c3615 a b) := tc_sym (p34054 a b)
theorem p34077 : (c771 a b) * TCGen.eval a b TCGen.A = (c7404 a b) := tc_cong a b (p34076 a b) (p32695 a b) rfl
theorem p34078 : (c7404 a b) * TCGen.eval a b TCGen.a = (c771 a b) := tc_inv a b (p34077 a b)
theorem p34079 : (c771 a b) = (c3615 a b) := tc_sym (p34054 a b)
theorem p34080 : (c778 a b) = (c3614 a b) := tc_col a b (p34079 a b) (p14330 a b) (p11746 a b)
theorem p34081 : (c3614 a b) = (c778 a b) := tc_sym (p34080 a b)
theorem p34082 : (c771 a b) = (c3615 a b) := tc_sym (p34054 a b)
theorem p34083 : (c770 a b) = (c3704 a b) := tc_col a b (p34082 a b) (p2276 a b) (p12277 a b)
theorem p34084 : (c3704 a b) = (c770 a b) := tc_sym (p34083 a b)
theorem p34085 : (c6542 a b) = (c6550 a b) := tc_sym (p34069 a b)
theorem p34086 : (c6542 a b) * TCGen.eval a b TCGen.B = (c6551 a b) := tc_cong a b (p34085 a b) (p26271 a b) rfl
theorem p34087 : (c6551 a b) * TCGen.eval a b TCGen.b = (c6542 a b) := tc_inv a b (p34086 a b)
theorem p34088 : (c3654 a b) = (c4159 a b) := tc_sym (p34075 a b)
theorem p34089 : (c3654 a b) * TCGen.eval a b TCGen.B = (c4153 a b) := tc_cong a b (p34088 a b) (p14246 a b) rfl
theorem p34091 : (c778 a b) = (c3614 a b) := tc_sym (p34081 a b)
theorem p34092 : (c778 a b) * TCGen.eval a b TCGen.A = (c3613 a b) := tc_cong a b (p34091 a b) (p11744 a b) rfl
theorem p34093 : (c3613 a b) * TCGen.eval a b TCGen.a = (c778 a b) := tc_inv a b (p34092 a b)
theorem p34094 : (c778 a b) = (c3614 a b) := tc_sym (p34081 a b)
theorem p34095 : (c769 a b) = (c3723 a b) := tc_col a b (p34094 a b) (p2371 a b) (p32108 a b)
theorem p34096 : (c3723 a b) = (c769 a b) := tc_sym (p34095 a b)
theorem p34097 : (c770 a b) = (c3704 a b) := tc_sym (p34084 a b)
theorem p34098 : (c770 a b) * TCGen.eval a b TCGen.a = (c3753 a b) := tc_cong a b (p34097 a b) (p12405 a b) rfl
theorem p34099 : (c3753 a b) * TCGen.eval a b TCGen.A = (c770 a b) := tc_inv a b (p34098 a b)
theorem p34100 : (c770 a b) = (c3704 a b) := tc_sym (p34084 a b)
theorem p34101 : (c770 a b) * TCGen.eval a b TCGen.A = (c2276 a b) := tc_cong a b (p34100 a b) (p12275 a b) rfl
theorem p34102 : (c2276 a b) * TCGen.eval a b TCGen.a = (c770 a b) := tc_inv a b (p34101 a b)
theorem p34103 : (c769 a b) = (c3723 a b) := tc_sym (p34096 a b)
theorem p34104 : (c769 a b) * TCGen.eval a b TCGen.a = (c3724 a b) := tc_cong a b (p34103 a b) (p12336 a b) rfl
theorem p34105 : (c3724 a b) * TCGen.eval a b TCGen.A = (c769 a b) := tc_inv a b (p34104 a b)
theorem p34106 : (c769 a b) = (c3723 a b) := tc_sym (p34096 a b)
theorem p34107 : (c768 a b) = (c3803 a b) := tc_col a b (p34106 a b) (p2272 a b) (p12536 a b)
theorem p34108 : (c3803 a b) = (c768 a b) := tc_sym (p34107 a b)
theorem p34109 : (c768 a b) = (c3803 a b) := tc_sym (p34108 a b)
theorem p34110 : (c803 a b) = (c3802 a b) := tc_col a b (p34109 a b) (p2372 a b) (p12534 a b)
theorem p34111 : (c3802 a b) = (c803 a b) := tc_sym (p34110 a b)
theorem p34112 : (c803 a b) = (c3802 a b) := tc_sym (p34111 a b)
theorem p34113 : (c803 a b) * TCGen.eval a b TCGen.a = (c3801 a b) := tc_cong a b (p34112 a b) (p12532 a b) rfl
theorem p34114 : (c3801 a b) * TCGen.eval a b TCGen.A = (c803 a b) := tc_inv a b (p34113 a b)
theorem p34115 : (c6618 a b) * TCGen.eval a b TCGen.a = (c7710 a b) := rfl
theorem p34117 : (c7710 a b) * TCGen.eval a b TCGen.a = (c7711 a b) := rfl
theorem p34119 : (c7711 a b) * TCGen.eval a b TCGen.B = (c7712 a b) := rfl
theorem p34121 : (c7712 a b) * TCGen.eval a b TCGen.B = (c7525 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c295 a b)) (p780 a b)) (p22500 a b)) (p22508 a b)) (p22510 a b)) (p29571 a b)) (p11098 a b)) (p11096 a b)) (p26489 a b)) (p34115 a b)) (p34117 a b)) (p34119 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c295 a b)) (p33472 a b)) (p24811 a b)) (p33443 a b)) (p33267 a b)) rfl
theorem p34122 : (c7525 a b) * TCGen.eval a b TCGen.b = (c7712 a b) := tc_inv a b (p34121 a b)
theorem p34123 : (c3774 a b) * TCGen.eval a b TCGen.a = (c7713 a b) := rfl
theorem p34124 : (c7713 a b) * TCGen.eval a b TCGen.A = (c3774 a b) := tc_inv a b (p34123 a b)
theorem p34125 : (c7713 a b) * TCGen.eval a b TCGen.b = (c7714 a b) := rfl
theorem p34126 : (c7714 a b) * TCGen.eval a b TCGen.B = (c7713 a b) := tc_inv a b (p34125 a b)
theorem p34127 : (c7714 a b) * TCGen.eval a b TCGen.a = (c7715 a b) := rfl
theorem p34128 : (c7715 a b) * TCGen.eval a b TCGen.A = (c7714 a b) := tc_inv a b (p34127 a b)
theorem p34129 : (c7715 a b) * TCGen.eval a b TCGen.B = (c7716 a b) := rfl
theorem p34130 : (c7716 a b) * TCGen.eval a b TCGen.b = (c7715 a b) := tc_inv a b (p34129 a b)
theorem p34131 : (c7716 a b) * TCGen.eval a b TCGen.a = (c1344 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c295 a b)) (p780 a b)) (p10844 a b)) (p11389 a b)) (p22486 a b)) (p22488 a b)) (p7216 a b)) (p22556 a b)) (p12460 a b)) (p34123 a b)) (p34125 a b)) (p34127 a b)) (p34129 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c295 a b)) (p33472 a b)) (p24810 a b)) (p4035 a b)) rfl
theorem p34132 : (c1344 a b) * TCGen.eval a b TCGen.A = (c7716 a b) := tc_inv a b (p34131 a b)
theorem p34133 : (c3844 a b) * TCGen.eval a b TCGen.a = (c7717 a b) := rfl
theorem p34134 : (c7717 a b) * TCGen.eval a b TCGen.A = (c3844 a b) := tc_inv a b (p34133 a b)
theorem p34135 : (c7717 a b) * TCGen.eval a b TCGen.b = (c7718 a b) := rfl
theorem p34136 : (c7718 a b) * TCGen.eval a b TCGen.B = (c7717 a b) := tc_inv a b (p34135 a b)
theorem p34137 : (c7718 a b) * TCGen.eval a b TCGen.A = (c7658 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c295 a b)) (p780 a b)) (p10844 a b)) (p11544 a b)) (p11542 a b)) (p11540 a b)) (p33964 a b)) (p29266 a b)) (p12685 a b)) (p34133 a b)) (p34135 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c295 a b)) (p779 a b)) (p33432 a b)) (p33230 a b)) (p33228 a b)) (p33681 a b)) rfl
theorem p34138 : (c7658 a b) * TCGen.eval a b TCGen.a = (c7718 a b) := tc_inv a b (p34137 a b)
theorem p34139 : (c6864 a b) * TCGen.eval a b TCGen.a = (c7719 a b) := rfl
theorem p34141 : (c7719 a b) * TCGen.eval a b TCGen.b = (c7720 a b) := rfl
theorem p34143 : (c7720 a b) * TCGen.eval a b TCGen.A = (c7721 a b) := rfl
theorem p34145 : (c7721 a b) * TCGen.eval a b TCGen.B = (c7722 a b) := rfl
theorem p34147 : (c7722 a b) * TCGen.eval a b TCGen.a = (c7593 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c295 a b)) (p780 a b)) (p10844 a b)) (p11544 a b)) (p22582 a b)) (p22945 a b)) (p27571 a b)) (p27580 a b)) (p27578 a b)) (p34139 a b)) (p34141 a b)) (p34143 a b)) (p34145 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c295 a b)) (p33472 a b)) (p33838 a b)) (p33843 a b)) rfl
theorem p34149 : (c1340 a b) * TCGen.eval a b TCGen.b = (c1343 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c295 a b)) (p780 a b)) (p10844 a b)) (p22122 a b)) (p22135 a b)) (p784 a b)) (p563 a b)) (p504 a b)) (p4011 a b)) (p4006 a b)) (p4023 a b)) (p4025 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c295 a b)) (p779 a b)) (p33017 a b)) (p24812 a b)) (p24810 a b)) rfl
theorem p34150 : (c1340 a b) = (c1344 a b) := tc_col_i a b (p34149 a b) (p4035 a b) rfl
theorem p34151 : (c1344 a b) = (c1340 a b) := tc_sym (p34150 a b)
theorem p34152 : (c1340 a b) = (c1344 a b) := tc_sym (p34151 a b)
theorem p34153 : (c1341 a b) = (c1345 a b) := tc_col a b (p34152 a b) (p4027 a b) (p4037 a b)
theorem p34154 : (c1345 a b) = (c1341 a b) := tc_sym (p34153 a b)
theorem p34155 : (c1340 a b) = (c1344 a b) := tc_sym (p34151 a b)
theorem p34156 : (c1340 a b) * TCGen.eval a b TCGen.A = (c7716 a b) := tc_cong a b (p34155 a b) (p34132 a b) rfl
theorem p34157 : (c7716 a b) * TCGen.eval a b TCGen.a = (c1340 a b) := tc_inv a b (p34156 a b)
theorem p34158 : (c1340 a b) = (c1344 a b) := tc_sym (p34151 a b)
theorem p34159 : (c1340 a b) * TCGen.eval a b TCGen.b = (c1343 a b) := tc_cong a b (p34158 a b) (p4036 a b) rfl
theorem p34160 : (c1343 a b) * TCGen.eval a b TCGen.B = (c1340 a b) := tc_inv a b (p34159 a b)
theorem p34161 : (c1340 a b) = (c1344 a b) := tc_sym (p34151 a b)
theorem p34162 : (c1339 a b) = (c6269 a b) := tc_col a b (p34161 a b) (p4026 a b) (p24829 a b)
theorem p34163 : (c6269 a b) = (c1339 a b) := tc_sym (p34162 a b)
theorem p34164 : (c1341 a b) = (c1345 a b) := tc_sym (p34154 a b)
theorem p34165 : (c1457 a b) = (c1346 a b) := tc_col a b (p34164 a b) (p4361 a b) (p4039 a b)
theorem p34166 : (c1346 a b) = (c1457 a b) := tc_sym (p34165 a b)
theorem p34167 : (c1457 a b) = (c1346 a b) := tc_sym (p34166 a b)
theorem p34168 : (c1339 a b) = (c6269 a b) := tc_sym (p34163 a b)
theorem p34169 : (c3004 a b) = (c6270 a b) := tc_col a b (p34168 a b) (p24740 a b) (p24831 a b)
theorem p34170 : (c6270 a b) = (c3004 a b) := tc_sym (p34169 a b)
theorem p34171 : (c1339 a b) = (c6269 a b) := tc_sym (p34163 a b)
theorem p34172 : (c6285 a b) = (c7646 a b) := tc_col a b (p34171 a b) (p24896 a b) (p33651 a b)
theorem p34173 : (c7646 a b) = (c6285 a b) := tc_sym (p34172 a b)
theorem p34174 : (c1346 a b) = (c1457 a b) := tc_sym (p34167 a b)
theorem p34175 : (c1402 a b) = (c1456 a b) := tc_col a b (p34174 a b) (p4188 a b) (p4359 a b)
theorem p34176 : (c1456 a b) = (c1402 a b) := tc_sym (p34175 a b)
theorem p34177 : (c1346 a b) = (c1457 a b) := tc_sym (p34167 a b)
theorem p34178 : (c1346 a b) * TCGen.eval a b TCGen.b = (c1341 a b) := tc_cong a b (p34177 a b) (p4360 a b) rfl
theorem p34179 : (c1341 a b) * TCGen.eval a b TCGen.B = (c1346 a b) := tc_inv a b (p34178 a b)
theorem p34180 : (c3004 a b) = (c6270 a b) := tc_sym (p34170 a b)
theorem p34181 : (c3003 a b) = (c3007 a b) := tc_col a b (p34180 a b) (p9873 a b) (p24833 a b)
theorem p34182 : (c3007 a b) = (c3003 a b) := tc_sym (p34181 a b)
theorem p34183 : (c6285 a b) = (c7646 a b) := tc_sym (p34173 a b)
theorem p34184 : (c6285 a b) * TCGen.eval a b TCGen.B = (c7645 a b) := tc_cong a b (p34183 a b) (p33649 a b) rfl
theorem p34185 : (c7645 a b) * TCGen.eval a b TCGen.b = (c6285 a b) := tc_inv a b (p34184 a b)
theorem p34186 : (c1402 a b) = (c1456 a b) := tc_sym (p34176 a b)
theorem p34187 : (c1459 a b) = (c1455 a b) := tc_col a b (p34186 a b) (p4365 a b) (p4357 a b)
theorem p34188 : (c1455 a b) = (c1459 a b) := tc_sym (p34187 a b)
theorem p34189 : (c1459 a b) = (c1455 a b) := tc_sym (p34188 a b)
theorem p34190 : (c3003 a b) = (c3007 a b) := tc_sym (p34182 a b)
theorem p34191 : (c3002 a b) = (c3006 a b) := tc_col a b (p34190 a b) (p9871 a b) (p9881 a b)
theorem p34192 : (c3006 a b) = (c3002 a b) := tc_sym (p34191 a b)
theorem p34193 : (c3003 a b) = (c3007 a b) := tc_sym (p34182 a b)
theorem p34194 : (c3003 a b) * TCGen.eval a b TCGen.B = (c3008 a b) := tc_cong a b (p34193 a b) (p9882 a b) rfl
theorem p34196 : (c1455 a b) = (c1459 a b) := tc_sym (p34189 a b)
theorem p34197 : (c1455 a b) * TCGen.eval a b TCGen.b = (c1402 a b) := tc_cong a b (p34196 a b) (p4366 a b) rfl
theorem p34198 : (c1402 a b) * TCGen.eval a b TCGen.B = (c1455 a b) := tc_inv a b (p34197 a b)
theorem p34199 : (c3002 a b) = (c3006 a b) := tc_sym (p34192 a b)
theorem p34200 : (c3002 a b) * TCGen.eval a b TCGen.b = (c3005 a b) := tc_cong a b (p34199 a b) (p9879 a b) rfl
theorem p34201 : (c3005 a b) * TCGen.eval a b TCGen.B = (c3002 a b) := tc_inv a b (p34200 a b)
theorem p34202 : (c7702 a b) * TCGen.eval a b TCGen.B = (c7723 a b) := rfl
theorem p34203 : (c7723 a b) * TCGen.eval a b TCGen.b = (c7702 a b) := tc_inv a b (p34202 a b)
theorem p34204 : (c7723 a b) * TCGen.eval a b TCGen.a = (c7724 a b) := rfl
theorem p34205 : (c7724 a b) * TCGen.eval a b TCGen.A = (c7723 a b) := tc_inv a b (p34204 a b)
theorem p34206 : (c7724 a b) * TCGen.eval a b TCGen.a = (c7725 a b) := rfl
theorem p34207 : (c7725 a b) * TCGen.eval a b TCGen.A = (c7724 a b) := tc_inv a b (p34206 a b)
theorem p34208 : (c7725 a b) * TCGen.eval a b TCGen.B = (c5685 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c296 a b)) (p22500 a b)) (p28286 a b)) (p33815 a b)) (p33599 a b)) (p33900 a b)) (p34202 a b)) (p34204 a b)) (p34206 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c296 a b)) (p10844 a b)) (p11544 a b)) (p22579 a b)) rfl
theorem p34209 : (c5685 a b) * TCGen.eval a b TCGen.b = (c7725 a b) := tc_inv a b (p34208 a b)
theorem p34210 : (c7279 a b) * TCGen.eval a b TCGen.b = (c5395 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c296 a b)) (p22500 a b)) (p28286 a b)) (p28314 a b)) (p33831 a b)) (p33832 a b)) (p28316 a b)) (p31591 a b)) (p33864 a b)) (p33865 a b)) (p31589 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c296 a b)) (p22500 a b)) (p22508 a b)) (p29583 a b)) (p28614 a b)) (p28615 a b)) rfl
theorem p34211 : (c7279 a b) = (c1449 a b) := tc_col_i a b (p34210 a b) (p28662 a b) rfl
theorem p34212 : (c1449 a b) = (c7279 a b) := tc_sym (p34211 a b)
theorem p34213 : (c7279 a b) = (c1449 a b) := tc_sym (p34212 a b)
theorem p34214 : (c1449 a b) = (c7279 a b) := tc_sym (p34213 a b)
theorem p34215 : (c2871 a b) = (c7280 a b) := tc_col a b (p34214 a b) (p28690 a b) (p31588 a b)
theorem p34216 : (c7280 a b) = (c2871 a b) := tc_sym (p34215 a b)
theorem p34217 : (c1449 a b) = (c7279 a b) := tc_sym (p34213 a b)
theorem p34218 : (c1321 a b) = (c7278 a b) := tc_col a b (p34217 a b) (p28696 a b) (p31587 a b)
theorem p34219 : (c7278 a b) = (c1321 a b) := tc_sym (p34218 a b)
theorem p34220 : (c2871 a b) = (c7280 a b) := tc_sym (p34216 a b)
theorem p34221 : (c2871 a b) * TCGen.eval a b TCGen.A = (c7625 a b) := tc_cong a b (p34220 a b) (p33864 a b) rfl
theorem p34222 : (c7625 a b) * TCGen.eval a b TCGen.a = (c2871 a b) := tc_inv a b (p34221 a b)
theorem p34223 : (c2871 a b) = (c7280 a b) := tc_sym (p34216 a b)
theorem p34224 : (c2870 a b) = (c7104 a b) := tc_col a b (p34223 a b) (p9443 a b) (p31590 a b)
theorem p34225 : (c7104 a b) = (c2870 a b) := tc_sym (p34224 a b)
theorem p34226 : (c1321 a b) = (c7278 a b) := tc_sym (p34219 a b)
theorem p34227 : (c599 a b) = (c7277 a b) := tc_col a b (p34226 a b) (p3939 a b) (p31585 a b)
theorem p34228 : (c7277 a b) = (c599 a b) := tc_sym (p34227 a b)
theorem p34229 : (c2870 a b) = (c7104 a b) := tc_sym (p34225 a b)
theorem p34230 : (c2870 a b) * TCGen.eval a b TCGen.a = (c1536 a b) := tc_cong a b (p34229 a b) (p28318 a b) rfl
theorem p34231 : (c1536 a b) * TCGen.eval a b TCGen.A = (c2870 a b) := tc_inv a b (p34230 a b)
theorem p34232 : (c2870 a b) = (c7104 a b) := tc_sym (p34225 a b)
theorem p34233 : (c2869 a b) = (c7103 a b) := tc_col a b (p34232 a b) (p9441 a b) (p28317 a b)
theorem p34234 : (c7103 a b) = (c2869 a b) := tc_sym (p34233 a b)
theorem p34235 : (c599 a b) = (c7277 a b) := tc_sym (p34228 a b)
theorem p34236 : (c596 a b) = (c7276 a b) := tc_col a b (p34235 a b) (p1819 a b) (p31583 a b)
theorem p34237 : (c7276 a b) = (c596 a b) := tc_sym (p34236 a b)
theorem p34238 : (c2869 a b) = (c7103 a b) := tc_sym (p34234 a b)
theorem p34239 : (c2869 a b) * TCGen.eval a b TCGen.A = (c1537 a b) := tc_cong a b (p34238 a b) (p33831 a b) rfl
theorem p34240 : (c1537 a b) * TCGen.eval a b TCGen.a = (c2869 a b) := tc_inv a b (p34239 a b)
theorem p34244 : (c2869 a b) = (c7103 a b) := tc_sym (p34234 a b)
theorem p34245 : (c2869 a b) * TCGen.eval a b TCGen.B = (c7097 a b) := tc_cong a b (p34244 a b) (p28315 a b) rfl
theorem p34246 : (c7097 a b) * TCGen.eval a b TCGen.b = (c2869 a b) := tc_inv a b (p34245 a b)
theorem p34247 : (c596 a b) = (c7276 a b) := tc_sym (p34237 a b)
theorem p34248 : (c690 a b) = (c7275 a b) := tc_col a b (p34247 a b) (p19236 a b) (p31581 a b)
theorem p34249 : (c7275 a b) = (c690 a b) := tc_sym (p34248 a b)
theorem p34250 : (c690 a b) = (c7275 a b) := tc_sym (p34249 a b)
theorem p34251 : (c689 a b) = (c7274 a b) := tc_col a b (p34250 a b) (p2066 a b) (p31579 a b)
theorem p34252 : (c7274 a b) = (c689 a b) := tc_sym (p34251 a b)
theorem p34253 : (c689 a b) = (c7274 a b) := tc_sym (p34252 a b)
theorem p34254 : (c4134 a b) = (c1342 a b) := tc_col a b (p34253 a b) (p14174 a b) (p31577 a b)
theorem p34255 : (c1342 a b) = (c4134 a b) := tc_sym (p34254 a b)
theorem p34256 : (c4134 a b) = (c1342 a b) := tc_sym (p34255 a b)
theorem p34257 : (c1342 a b) = (c4134 a b) := tc_sym (p34256 a b)
theorem p34258 : (c1342 a b) * TCGen.eval a b TCGen.a = (c689 a b) := tc_cong a b (p34257 a b) (p14173 a b) rfl
theorem p34259 : (c689 a b) * TCGen.eval a b TCGen.A = (c1342 a b) := tc_inv a b (p34258 a b)
theorem p34260 : (c1342 a b) = (c4134 a b) := tc_sym (p34256 a b)
theorem p34261 : (c1440 a b) = (c4133 a b) := tc_col a b (p34260 a b) (p4321 a b) (p14172 a b)
theorem p34262 : (c4133 a b) = (c1440 a b) := tc_sym (p34261 a b)
theorem p34263 : (c1440 a b) = (c4133 a b) := tc_sym (p34262 a b)
theorem p34264 : (c1440 a b) * TCGen.eval a b TCGen.B = (c4132 a b) := tc_cong a b (p34263 a b) (p14170 a b) rfl
theorem p34265 : (c4132 a b) * TCGen.eval a b TCGen.b = (c1440 a b) := tc_inv a b (p34264 a b)
theorem p34266 : (c2868 a b) * TCGen.eval a b TCGen.a = (c7726 a b) := rfl
theorem p34267 : (c7726 a b) * TCGen.eval a b TCGen.A = (c2868 a b) := tc_inv a b (p34266 a b)
theorem p34268 : (c7726 a b) * TCGen.eval a b TCGen.a = (c7727 a b) := rfl
theorem p34269 : (c7727 a b) * TCGen.eval a b TCGen.A = (c7726 a b) := tc_inv a b (p34268 a b)
theorem p34270 : (c7727 a b) * TCGen.eval a b TCGen.b = (c7728 a b) := rfl
theorem p34271 : (c7728 a b) * TCGen.eval a b TCGen.B = (c7727 a b) := tc_inv a b (p34270 a b)
theorem p34272 : (c7728 a b) * TCGen.eval a b TCGen.b = (c7729 a b) := rfl
theorem p34273 : (c7729 a b) * TCGen.eval a b TCGen.B = (c7728 a b) := tc_inv a b (p34272 a b)
theorem p34274 : (c7729 a b) * TCGen.eval a b TCGen.a = (c5775 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c296 a b)) (p22500 a b)) (p28286 a b)) (p34246 a b)) (p9439 a b)) (p34266 a b)) (p34268 a b)) (p34270 a b)) (p34272 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c296 a b)) (p782 a b)) (p22134 a b)) (p22114 a b)) (p11371 a b)) (p11411 a b)) (p11556 a b)) (p23161 a b)) rfl
theorem p34275 : (c5775 a b) * TCGen.eval a b TCGen.A = (c7729 a b) := tc_inv a b (p34274 a b)
theorem p34276 : (c7632 a b) * TCGen.eval a b TCGen.B = (c7730 a b) := rfl
theorem p34277 : (c7730 a b) * TCGen.eval a b TCGen.b = (c7632 a b) := tc_inv a b (p34276 a b)
theorem p34278 : (c7730 a b) * TCGen.eval a b TCGen.A = (c7731 a b) := rfl
theorem p34279 : (c7731 a b) * TCGen.eval a b TCGen.a = (c7730 a b) := tc_inv a b (p34278 a b)
theorem p34280 : (c7730 a b) * TCGen.eval a b TCGen.a = (c7732 a b) := rfl
theorem p34281 : (c7732 a b) * TCGen.eval a b TCGen.A = (c7730 a b) := tc_inv a b (p34280 a b)
theorem p34282 : (c7732 a b) * TCGen.eval a b TCGen.B = (c7105 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c296 a b)) (p22500 a b)) (p28286 a b)) (p33815 a b)) (p33741 a b)) (p33740 a b)) (p33599 a b)) (p34276 a b)) (p34278 a b)) (p34279 a b)) (p34280 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c296 a b)) (p22500 a b)) (p22502 a b)) (p28394 a b)) (p33861 a b)) (p33862 a b)) rfl
theorem p34283 : (c7105 a b) * TCGen.eval a b TCGen.b = (c7732 a b) := tc_inv a b (p34282 a b)
theorem p34284 : (c7692 a b) * TCGen.eval a b TCGen.a = (c7733 a b) := rfl
theorem p34286 : (c7733 a b) * TCGen.eval a b TCGen.a = (c7734 a b) := rfl
theorem p34288 : (c7734 a b) * TCGen.eval a b TCGen.B = (c7735 a b) := rfl
theorem p34290 : (c7735 a b) * TCGen.eval a b TCGen.B = (c7729 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c296 a b)) (p22500 a b)) (p28286 a b)) (p33815 a b)) (p33771 a b)) (p34284 a b)) (p34286 a b)) (p34288 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c296 a b)) (p10844 a b)) (p22122 a b)) (p22114 a b)) (p11371 a b)) (p11388 a b)) (p13832 a b)) (p23161 a b)) (p34275 a b)) rfl
theorem p34291 : (c7729 a b) * TCGen.eval a b TCGen.b = (c7735 a b) := tc_inv a b (p34290 a b)
theorem p34292 : (c5391 a b) * TCGen.eval a b TCGen.a = (c7736 a b) := rfl
theorem p34293 : (c7736 a b) * TCGen.eval a b TCGen.A = (c5391 a b) := tc_inv a b (p34292 a b)
theorem p34294 : (c7736 a b) * TCGen.eval a b TCGen.B = (c7737 a b) := rfl
theorem p34295 : (c7737 a b) * TCGen.eval a b TCGen.b = (c7736 a b) := tc_inv a b (p34294 a b)
theorem p34296 : (c7737 a b) * TCGen.eval a b TCGen.a = (c7738 a b) := rfl
theorem p34297 : (c7738 a b) * TCGen.eval a b TCGen.A = (c7737 a b) := tc_inv a b (p34296 a b)
theorem p34298 : (c7738 a b) * TCGen.eval a b TCGen.b = (c7739 a b) := rfl
theorem p34299 : (c7739 a b) * TCGen.eval a b TCGen.B = (c7738 a b) := tc_inv a b (p34298 a b)
theorem p34300 : (c7739 a b) * TCGen.eval a b TCGen.a = (c5605 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c296 a b)) (p22500 a b)) (p22502 a b)) (p28396 a b)) (p11219 a b)) (p20689 a b)) (p20691 a b)) (p34292 a b)) (p34294 a b)) (p34296 a b)) (p34298 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c296 a b)) (p10844 a b)) (p11544 a b)) (p22582 a b)) (p22699 a b)) (p21908 a b)) rfl
theorem p34301 : (c5605 a b) * TCGen.eval a b TCGen.A = (c7739 a b) := tc_inv a b (p34300 a b)
theorem p34302 : (c7732 a b) * TCGen.eval a b TCGen.a = (c7740 a b) := rfl
theorem p34303 : (c7740 a b) * TCGen.eval a b TCGen.A = (c7732 a b) := tc_inv a b (p34302 a b)
theorem p34304 : (c7740 a b) * TCGen.eval a b TCGen.b = (c7741 a b) := rfl
theorem p34305 : (c7741 a b) * TCGen.eval a b TCGen.B = (c7740 a b) := tc_inv a b (p34304 a b)
theorem p34306 : (c7741 a b) * TCGen.eval a b TCGen.A = (c7742 a b) := rfl
theorem p34307 : (c7742 a b) * TCGen.eval a b TCGen.a = (c7741 a b) := tc_inv a b (p34306 a b)
theorem p34308 : (c7742 a b) * TCGen.eval a b TCGen.b = (c7743 a b) := rfl
theorem p34309 : (c7743 a b) * TCGen.eval a b TCGen.B = (c7742 a b) := tc_inv a b (p34308 a b)
theorem p34310 : (c7743 a b) * TCGen.eval a b TCGen.a = (c5297 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c296 a b)) (p22500 a b)) (p22502 a b)) (p28394 a b)) (p34283 a b)) (p34302 a b)) (p34304 a b)) (p34306 a b)) (p34308 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c296 a b)) (p782 a b)) (p784 a b)) (p833 a b)) (p3995 a b)) (p4951 a b)) (p19411 a b)) (p20067 a b)) rfl
theorem p34311 : (c5297 a b) * TCGen.eval a b TCGen.A = (c7743 a b) := tc_inv a b (p34310 a b)
theorem p34312 : (c7105 a b) * TCGen.eval a b TCGen.B = (c7744 a b) := rfl
theorem p34313 : (c7744 a b) * TCGen.eval a b TCGen.b = (c7105 a b) := tc_inv a b (p34312 a b)
theorem p34314 : (c7744 a b) * TCGen.eval a b TCGen.a = (c7745 a b) := rfl
theorem p34315 : (c7745 a b) * TCGen.eval a b TCGen.A = (c7744 a b) := tc_inv a b (p34314 a b)
theorem p34316 : (c7745 a b) * TCGen.eval a b TCGen.b = (c7746 a b) := rfl
theorem p34317 : (c7746 a b) * TCGen.eval a b TCGen.B = (c7745 a b) := tc_inv a b (p34316 a b)
theorem p34318 : (c7746 a b) * TCGen.eval a b TCGen.A = (c7747 a b) := rfl
theorem p34319 : (c7747 a b) * TCGen.eval a b TCGen.a = (c7746 a b) := tc_inv a b (p34318 a b)
theorem p34320 : (c7747 a b) * TCGen.eval a b TCGen.B = (c7748 a b) := rfl
theorem p34321 : (c7748 a b) * TCGen.eval a b TCGen.b = (c7747 a b) := tc_inv a b (p34320 a b)
theorem p34322 : (c7748 a b) * TCGen.eval a b TCGen.a = (c7749 a b) := rfl
theorem p34323 : (c7749 a b) * TCGen.eval a b TCGen.A = (c7748 a b) := tc_inv a b (p34322 a b)
theorem p34324 : (c7749 a b) * TCGen.eval a b TCGen.b = (c7750 a b) := rfl
theorem p34325 : (c7750 a b) * TCGen.eval a b TCGen.B = (c7749 a b) := tc_inv a b (p34324 a b)
theorem p34326 : (c7750 a b) * TCGen.eval a b TCGen.A = (c5796 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c296 a b)) (p22500 a b)) (p22502 a b)) (p28394 a b)) (p34312 a b)) (p34314 a b)) (p34316 a b)) (p34318 a b)) (p34320 a b)) (p34322 a b)) (p34324 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c296 a b)) (p10844 a b)) (p11389 a b)) (p22486 a b)) (p23224 a b)) (p23222 a b)) rfl
theorem p34327 : (c5796 a b) * TCGen.eval a b TCGen.a = (c7750 a b) := tc_inv a b (p34326 a b)
theorem p34328 : (c6447 a b) * TCGen.eval a b TCGen.b = (c7751 a b) := rfl
theorem p34329 : (c7751 a b) * TCGen.eval a b TCGen.B = (c6447 a b) := tc_inv a b (p34328 a b)
theorem p34330 : (c7751 a b) * TCGen.eval a b TCGen.b = (c6474 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c296 a b)) (p22500 a b)) (p22502 a b)) (p22504 a b)) (p22511 a b)) (p33942 a b)) (p25896 a b)) (p34328 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c296 a b)) (p782 a b)) (p22134 a b)) (p22121 a b)) (p11544 a b)) (p22582 a b)) (p24972 a b)) (p24973 a b)) (p33935 a b)) rfl
theorem p34331 : (c6474 a b) * TCGen.eval a b TCGen.B = (c7751 a b) := tc_inv a b (p34330 a b)
theorem p34332 : (c7094 a b) * TCGen.eval a b TCGen.a = (c1544 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c297 a b)) (p784 a b)) (p564 a b)) (p3628 a b)) (p4710 a b)) (p19209 a b)) (p28278 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c297 a b)) (p22134 a b)) (p22114 a b)) (p11371 a b)) (p3637 a b)) (p22108 a b)) (p4331 a b)) (p25324 a b)) (p4717 a b)) (p4715 a b)) rfl
theorem p34333 : (c7094 a b) = (c4432 a b) := tc_col_i a b (p34332 a b) (p19214 a b) rfl
theorem p34334 : (c4432 a b) = (c7094 a b) := tc_sym (p34333 a b)
theorem p34335 : (c7094 a b) = (c4432 a b) := tc_sym (p34334 a b)
theorem p34336 : (c4432 a b) = (c7094 a b) := tc_sym (p34335 a b)
theorem p34337 : (c4433 a b) = (c4789 a b) := tc_col a b (p34336 a b) (p15130 a b) (p28279 a b)
theorem p34338 : (c4789 a b) = (c4433 a b) := tc_sym (p34337 a b)
theorem p34339 : (c4432 a b) = (c7094 a b) := tc_sym (p34335 a b)
theorem p34340 : (c4432 a b) * TCGen.eval a b TCGen.b = (c7095 a b) := tc_cong a b (p34339 a b) (p28280 a b) rfl
theorem p34342 : (c4433 a b) = (c4789 a b) := tc_sym (p34338 a b)
theorem p34343 : (c4433 a b) * TCGen.eval a b TCGen.A = (c1543 a b) := tc_cong a b (p34342 a b) (p19208 a b) rfl
theorem p34344 : (c1543 a b) * TCGen.eval a b TCGen.a = (c4433 a b) := tc_inv a b (p34343 a b)
theorem p34345 : (c4433 a b) = (c4789 a b) := tc_sym (p34338 a b)
theorem p34346 : (c4433 a b) * TCGen.eval a b TCGen.b = (c4790 a b) := tc_cong a b (p34345 a b) (p16451 a b) rfl
theorem p34348 : (c4433 a b) = (c4789 a b) := tc_sym (p34338 a b)
theorem p34349 : (c4434 a b) = (c4797 a b) := tc_col a b (p34348 a b) (p15132 a b) (p16468 a b)
theorem p34350 : (c4797 a b) = (c4434 a b) := tc_sym (p34349 a b)
theorem p34351 : (c4434 a b) = (c4797 a b) := tc_sym (p34350 a b)
theorem p34352 : (c4435 a b) = (c5204 a b) := tc_col a b (p34351 a b) (p15134 a b) (p19251 a b)
theorem p34353 : (c5204 a b) = (c4435 a b) := tc_sym (p34352 a b)
theorem p34354 : (c4434 a b) = (c4797 a b) := tc_sym (p34350 a b)
theorem p34355 : (c4434 a b) * TCGen.eval a b TCGen.A = (c6185 a b) := tc_cong a b (p34354 a b) (p25257 a b) rfl
theorem p34357 : (c4434 a b) = (c4797 a b) := tc_sym (p34350 a b)
theorem p34358 : (c4434 a b) * TCGen.eval a b TCGen.B = (c4798 a b) := tc_cong a b (p34357 a b) (p16470 a b) rfl
theorem p34360 : (c4435 a b) = (c5204 a b) := tc_sym (p34353 a b)
theorem p34361 : (c4435 a b) * TCGen.eval a b TCGen.a = (c7453 a b) := tc_cong a b (p34360 a b) (p32980 a b) rfl
theorem p34362 : (c7453 a b) * TCGen.eval a b TCGen.A = (c4435 a b) := tc_inv a b (p34361 a b)
theorem p34363 : (c4435 a b) = (c5204 a b) := tc_sym (p34353 a b)
theorem p34364 : (c4436 a b) = (c5004 a b) := tc_col a b (p34363 a b) (p15136 a b) (p29098 a b)
theorem p34365 : (c5004 a b) = (c4436 a b) := tc_sym (p34364 a b)
theorem p34366 : (c4436 a b) = (c5004 a b) := tc_sym (p34365 a b)
theorem p34367 : (c4436 a b) * TCGen.eval a b TCGen.a = (c4607 a b) := tc_cong a b (p34366 a b) (p29088 a b) rfl
theorem p34368 : (c4607 a b) * TCGen.eval a b TCGen.A = (c4436 a b) := tc_inv a b (p34367 a b)
theorem p34369 : (c4436 a b) = (c5004 a b) := tc_sym (p34365 a b)
theorem p34370 : (c4437 a b) = (c5003 a b) := tc_col a b (p34369 a b) (p15138 a b) (p17071 a b)
theorem p34371 : (c5003 a b) = (c4437 a b) := tc_sym (p34370 a b)
theorem p34372 : (c4436 a b) = (c5004 a b) := tc_sym (p34365 a b)
theorem p34373 : (c4436 a b) * TCGen.eval a b TCGen.b = (c6002 a b) := tc_cong a b (p34372 a b) (p29094 a b) rfl
theorem p34374 : (c6002 a b) * TCGen.eval a b TCGen.B = (c4436 a b) := tc_inv a b (p34373 a b)
theorem p34375 : (c4437 a b) = (c5003 a b) := tc_sym (p34371 a b)
theorem p34376 : (c1919 a b) = (c5008 a b) := tc_col a b (p34375 a b) (p32819 a b) (p29124 a b)
theorem p34377 : (c5008 a b) = (c1919 a b) := tc_sym (p34376 a b)
theorem p34381 : (c1919 a b) = (c5008 a b) := tc_sym (p34377 a b)
theorem p34382 : (c1918 a b) = (c5001 a b) := tc_col a b (p34381 a b) (p5991 a b) (p17082 a b)
theorem p34383 : (c5001 a b) = (c1918 a b) := tc_sym (p34382 a b)
theorem p34384 : (c1918 a b) = (c5001 a b) := tc_sym (p34383 a b)
theorem p34385 : (c1917 a b) = (c4946 a b) := tc_col a b (p34384 a b) (p5989 a b) (p17065 a b)
theorem p34386 : (c4946 a b) = (c1917 a b) := tc_sym (p34385 a b)
theorem p34387 : (c1917 a b) = (c4946 a b) := tc_sym (p34386 a b)
theorem p34388 : (c4162 a b) = (c4870 a b) := tc_col a b (p34387 a b) (p22743 a b) (p16927 a b)
theorem p34389 : (c4870 a b) = (c4162 a b) := tc_sym (p34388 a b)
theorem p34390 : (c1917 a b) = (c4946 a b) := tc_sym (p34386 a b)
theorem p34391 : (c1917 a b) * TCGen.eval a b TCGen.b = (c4947 a b) := tc_cong a b (p34390 a b) (p16928 a b) rfl
theorem p34392 : (c4947 a b) * TCGen.eval a b TCGen.B = (c1917 a b) := tc_inv a b (p34391 a b)
theorem p34393 : (c1917 a b) = (c4946 a b) := tc_sym (p34386 a b)
theorem p34394 : (c1916 a b) = (c4949 a b) := tc_col a b (p34393 a b) (p5987 a b) (p16934 a b)
theorem p34395 : (c4949 a b) = (c1916 a b) := tc_sym (p34394 a b)
theorem p34396 : (c4162 a b) = (c4870 a b) := tc_sym (p34389 a b)
theorem p34397 : (c4162 a b) * TCGen.eval a b TCGen.A = (c4945 a b) := tc_cong a b (p34396 a b) (p16898 a b) rfl
theorem p34398 : (c4945 a b) * TCGen.eval a b TCGen.a = (c4162 a b) := tc_inv a b (p34397 a b)
theorem p34399 : (c4162 a b) = (c4870 a b) := tc_sym (p34389 a b)
theorem p34400 : (c4163 a b) = (c2836 a b) := tc_col a b (p34399 a b) (p14254 a b) (p16690 a b)
theorem p34401 : (c2836 a b) = (c4163 a b) := tc_sym (p34400 a b)
theorem p34402 : (c4163 a b) = (c2836 a b) := tc_sym (p34401 a b)
theorem p34403 : (c4162 a b) = (c4870 a b) := tc_sym (p34389 a b)
theorem p34404 : (c4162 a b) * TCGen.eval a b TCGen.B = (c783 a b) := tc_cong a b (p34403 a b) (p16909 a b) rfl
theorem p34405 : (c783 a b) * TCGen.eval a b TCGen.b = (c4162 a b) := tc_inv a b (p34404 a b)
theorem p34406 : (c1916 a b) = (c4949 a b) := tc_sym (p34395 a b)
theorem p34407 : (c1916 a b) * TCGen.eval a b TCGen.B = (c4950 a b) := tc_cong a b (p34406 a b) (p16936 a b) rfl
theorem p34408 : (c4950 a b) * TCGen.eval a b TCGen.b = (c1916 a b) := tc_inv a b (p34407 a b)
theorem p34409 : (c2836 a b) = (c4163 a b) := tc_sym (p34402 a b)
theorem p34410 : (c2837 a b) = (c4164 a b) := tc_col a b (p34409 a b) (p9334 a b) (p14256 a b)
theorem p34411 : (c4164 a b) = (c2837 a b) := tc_sym (p34410 a b)
theorem p34412 : (c2836 a b) = (c4163 a b) := tc_sym (p34402 a b)
theorem p34413 : (c2836 a b) * TCGen.eval a b TCGen.B = (c4162 a b) := tc_cong a b (p34412 a b) (p14255 a b) rfl
theorem p34414 : (c4162 a b) * TCGen.eval a b TCGen.b = (c2836 a b) := tc_inv a b (p34413 a b)
theorem p34415 : (c2837 a b) = (c4164 a b) := tc_sym (p34411 a b)
theorem p34416 : (c4855 a b) = (c4165 a b) := tc_col a b (p34415 a b) (p16653 a b) (p14258 a b)
theorem p34417 : (c4165 a b) = (c4855 a b) := tc_sym (p34416 a b)
theorem p34418 : (c4855 a b) = (c4165 a b) := tc_sym (p34417 a b)
theorem p34419 : (c4165 a b) = (c4855 a b) := tc_sym (p34418 a b)
theorem p34420 : (c4165 a b) * TCGen.eval a b TCGen.a = (c4856 a b) := tc_cong a b (p34419 a b) (p16655 a b) rfl
theorem p34421 : (c4856 a b) * TCGen.eval a b TCGen.A = (c4165 a b) := tc_inv a b (p34420 a b)
theorem p34422 : (c4165 a b) = (c4855 a b) := tc_sym (p34418 a b)
theorem p34423 : (c4165 a b) * TCGen.eval a b TCGen.b = (c4988 a b) := tc_cong a b (p34422 a b) (p17030 a b) rfl
theorem p34424 : (c4988 a b) * TCGen.eval a b TCGen.B = (c4165 a b) := tc_inv a b (p34423 a b)
theorem p34425 : (c4165 a b) = (c4855 a b) := tc_sym (p34418 a b)
theorem p34426 : (c4165 a b) * TCGen.eval a b TCGen.B = (c2837 a b) := tc_cong a b (p34425 a b) (p16654 a b) rfl
theorem p34427 : (c2837 a b) * TCGen.eval a b TCGen.b = (c4165 a b) := tc_inv a b (p34426 a b)
theorem p34428 : (c5707 a b) * TCGen.eval a b TCGen.a = (c3576 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c297 a b)) (p784 a b)) (p564 a b)) (p566 a b)) (p19063 a b)) (p18251 a b)) (p18238 a b)) (p2504 a b)) (p3476 a b)) (p12017 a b)) (p7640 a b)) (p12521 a b)) (p28403 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c297 a b)) (p22134 a b)) (p22121 a b)) (p11544 a b)) rfl
theorem p34429 : (c5707 a b) = (c5685 a b) := tc_col_i a b (p34428 a b) (p22579 a b) rfl
theorem p34430 : (c5685 a b) = (c5707 a b) := tc_sym (p34429 a b)
theorem p34431 : (c5707 a b) = (c5685 a b) := tc_sym (p34430 a b)
theorem p34432 : (c5685 a b) = (c5707 a b) := tc_sym (p34431 a b)
theorem p34433 : (c5716 a b) = (c3512 a b) := tc_col a b (p34432 a b) (p22866 a b) (p22819 a b)
theorem p34434 : (c3512 a b) = (c5716 a b) := tc_sym (p34433 a b)
theorem p34435 : (c5716 a b) = (c3512 a b) := tc_sym (p34434 a b)
theorem p34436 : (c5685 a b) = (c5707 a b) := tc_sym (p34431 a b)
theorem p34437 : (c7725 a b) = (c7106 a b) := tc_col a b (p34436 a b) (p34209 a b) (p28398 a b)
theorem p34438 : (c7106 a b) = (c7725 a b) := tc_sym (p34437 a b)
theorem p34439 : (c7725 a b) = (c7106 a b) := tc_sym (p34438 a b)
theorem p34440 : (c5685 a b) = (c5707 a b) := tc_sym (p34431 a b)
theorem p34441 : (c5685 a b) * TCGen.eval a b TCGen.B = (c3797 a b) := tc_cong a b (p34440 a b) (p28402 a b) rfl
theorem p34443 : (c3512 a b) = (c5716 a b) := tc_sym (p34435 a b)
theorem p34444 : (c3512 a b) * TCGen.eval a b TCGen.a = (c5685 a b) := tc_cong a b (p34443 a b) (p22865 a b) rfl
theorem p34445 : (c5685 a b) * TCGen.eval a b TCGen.A = (c3512 a b) := tc_inv a b (p34444 a b)
theorem p34446 : (c3512 a b) = (c5716 a b) := tc_sym (p34435 a b)
theorem p34447 : (c3513 a b) = (c7649 a b) := tc_col a b (p34446 a b) (p11391 a b) (p33873 a b)
theorem p34448 : (c7649 a b) = (c3513 a b) := tc_sym (p34447 a b)
theorem p34449 : (c3512 a b) = (c5716 a b) := tc_sym (p34435 a b)
theorem p34450 : (c5672 a b) = (c5715 a b) := tc_col a b (p34449 a b) (p22486 a b) (p22864 a b)
theorem p34451 : (c5715 a b) = (c5672 a b) := tc_sym (p34450 a b)
theorem p34452 : (c7106 a b) = (c7725 a b) := tc_sym (p34439 a b)
theorem p34453 : (c7106 a b) * TCGen.eval a b TCGen.A = (c7724 a b) := tc_cong a b (p34452 a b) (p34207 a b) rfl
theorem p34454 : (c7724 a b) * TCGen.eval a b TCGen.a = (c7106 a b) := tc_inv a b (p34453 a b)
theorem p34455 : (c7106 a b) = (c7725 a b) := tc_sym (p34439 a b)
theorem p34456 : (c7106 a b) * TCGen.eval a b TCGen.B = (c5685 a b) := tc_cong a b (p34455 a b) (p34208 a b) rfl
theorem p34457 : (c5685 a b) * TCGen.eval a b TCGen.b = (c7106 a b) := tc_inv a b (p34456 a b)
theorem p34458 : (c3513 a b) = (c7649 a b) := tc_sym (p34448 a b)
theorem p34459 : (c7538 a b) = (c7648 a b) := tc_col a b (p34458 a b) (p33305 a b) (p33659 a b)
theorem p34460 : (c7648 a b) = (c7538 a b) := tc_sym (p34459 a b)
theorem p34461 : (c5672 a b) = (c5715 a b) := tc_sym (p34451 a b)
theorem p34462 : (c5797 a b) = (c5714 a b) := tc_col a b (p34461 a b) (p23224 a b) (p22862 a b)
theorem p34463 : (c5714 a b) = (c5797 a b) := tc_sym (p34462 a b)
theorem p34464 : (c5797 a b) = (c5714 a b) := tc_sym (p34463 a b)
theorem p34465 : (c7538 a b) = (c7648 a b) := tc_sym (p34460 a b)
theorem p34466 : (c7601 a b) = (c7464 a b) := tc_col a b (p34465 a b) (p33518 a b) (p33657 a b)
theorem p34467 : (c7464 a b) = (c7601 a b) := tc_sym (p34466 a b)
theorem p34468 : (c7601 a b) = (c7464 a b) := tc_sym (p34467 a b)
theorem p34469 : (c5714 a b) = (c5797 a b) := tc_sym (p34464 a b)
theorem p34470 : (c5714 a b) * TCGen.eval a b TCGen.a = (c5672 a b) := tc_cong a b (p34469 a b) (p23223 a b) rfl
theorem p34471 : (c5672 a b) * TCGen.eval a b TCGen.A = (c5714 a b) := tc_inv a b (p34470 a b)
theorem p34472 : (c5714 a b) = (c5797 a b) := tc_sym (p34464 a b)
theorem p34473 : (c3430 a b) = (c5796 a b) := tc_col a b (p34472 a b) (p31288 a b) (p23222 a b)
theorem p34474 : (c5796 a b) = (c3430 a b) := tc_sym (p34473 a b)
theorem p34475 : (c5714 a b) = (c5797 a b) := tc_sym (p34464 a b)
theorem p34476 : (c5714 a b) * TCGen.eval a b TCGen.B = (c7521 a b) := tc_cong a b (p34475 a b) (p33255 a b) rfl
theorem p34477 : (c7521 a b) * TCGen.eval a b TCGen.b = (c5714 a b) := tc_inv a b (p34476 a b)
theorem p34478 : (c7464 a b) = (c7601 a b) := tc_sym (p34468 a b)
theorem p34479 : (c7464 a b) * TCGen.eval a b TCGen.a = (c7538 a b) := tc_cong a b (p34478 a b) (p33517 a b) rfl
theorem p34481 : (c7464 a b) = (c7601 a b) := tc_sym (p34468 a b)
theorem p34482 : (c7467 a b) = (c7600 a b) := tc_col a b (p34481 a b) (p33094 a b) (p33516 a b)
theorem p34483 : (c7600 a b) = (c7467 a b) := tc_sym (p34482 a b)
theorem p34484 : (c3430 a b) = (c5796 a b) := tc_sym (p34474 a b)
theorem p34485 : (c1323 a b) = (c7750 a b) := tc_col a b (p34484 a b) (p11073 a b) (p34327 a b)
theorem p34486 : (c7750 a b) = (c1323 a b) := tc_sym (p34485 a b)
theorem p34487 : (c3430 a b) = (c5796 a b) := tc_sym (p34474 a b)
theorem p34488 : (c3430 a b) * TCGen.eval a b TCGen.A = (c715 a b) := tc_cong a b (p34487 a b) (p23220 a b) rfl
theorem p34489 : (c715 a b) * TCGen.eval a b TCGen.a = (c3430 a b) := tc_inv a b (p34488 a b)
theorem p34490 : (c3430 a b) = (c5796 a b) := tc_sym (p34474 a b)
theorem p34491 : (c3429 a b) = (c7479 a b) := tc_col a b (p34490 a b) (p11072 a b) (p33257 a b)
theorem p34492 : (c7479 a b) = (c3429 a b) := tc_sym (p34491 a b)
theorem p34493 : (c7467 a b) = (c7600 a b) := tc_sym (p34483 a b)
theorem p34494 : (c7630 a b) = (c7599 a b) := tc_col a b (p34493 a b) (p33596 a b) (p33514 a b)
theorem p34495 : (c7599 a b) = (c7630 a b) := tc_sym (p34494 a b)
theorem p34496 : (c7630 a b) = (c7599 a b) := tc_sym (p34495 a b)
theorem p34497 : (c1323 a b) = (c7750 a b) := tc_sym (p34486 a b)
theorem p34498 : (c1322 a b) = (c7749 a b) := tc_col a b (p34497 a b) (p3944 a b) (p34325 a b)
theorem p34499 : (c7749 a b) = (c1322 a b) := tc_sym (p34498 a b)
theorem p34500 : (c3429 a b) = (c7479 a b) := tc_sym (p34492 a b)
theorem p34501 : (c3429 a b) * TCGen.eval a b TCGen.a = (c7480 a b) := tc_cong a b (p34500 a b) (p33136 a b) rfl
theorem p34502 : (c7480 a b) * TCGen.eval a b TCGen.A = (c3429 a b) := tc_inv a b (p34501 a b)
theorem p34503 : (c3429 a b) = (c7479 a b) := tc_sym (p34492 a b)
theorem p34504 : (c3428 a b) = (c7478 a b) := tc_col a b (p34503 a b) (p11070 a b) (p33135 a b)
theorem p34505 : (c7478 a b) = (c3428 a b) := tc_sym (p34504 a b)
theorem p34506 : (c3429 a b) = (c7479 a b) := tc_sym (p34492 a b)
theorem p34507 : (c3429 a b) * TCGen.eval a b TCGen.b = (c7521 a b) := tc_cong a b (p34506 a b) (p33252 a b) rfl
theorem p34508 : (c7521 a b) * TCGen.eval a b TCGen.B = (c3429 a b) := tc_inv a b (p34507 a b)
theorem p34509 : (c7599 a b) = (c7630 a b) := tc_sym (p34496 a b)
theorem p34510 : (c7599 a b) * TCGen.eval a b TCGen.a = (c7467 a b) := tc_cong a b (p34509 a b) (p33595 a b) rfl
theorem p34511 : (c7467 a b) * TCGen.eval a b TCGen.A = (c7599 a b) := tc_inv a b (p34510 a b)
theorem p34512 : (c7599 a b) = (c7630 a b) := tc_sym (p34496 a b)
theorem p34513 : (c7599 a b) * TCGen.eval a b TCGen.B = (c7629 a b) := tc_cong a b (p34512 a b) (p33594 a b) rfl
theorem p34515 : (c1322 a b) = (c7749 a b) := tc_sym (p34499 a b)
theorem p34516 : (c782 a b) = (c7748 a b) := tc_col a b (p34515 a b) (p31294 a b) (p34323 a b)
theorem p34517 : (c7748 a b) = (c782 a b) := tc_sym (p34516 a b)
theorem p34518 : (c3428 a b) = (c7478 a b) := tc_sym (p34505 a b)
theorem p34519 : (c3428 a b) * TCGen.eval a b TCGen.A = (c7520 a b) := tc_cong a b (p34518 a b) (p33235 a b) rfl
theorem p34520 : (c7520 a b) * TCGen.eval a b TCGen.a = (c3428 a b) := tc_inv a b (p34519 a b)
theorem p34524 : (c3428 a b) = (c7478 a b) := tc_sym (p34505 a b)
theorem p34525 : (c3427 a b) = (c7437 a b) := tc_col a b (p34524 a b) (p11068 a b) (p33133 a b)
theorem p34526 : (c7437 a b) = (c3427 a b) := tc_sym (p34525 a b)
theorem p34527 : (c782 a b) = (c7748 a b) := tc_sym (p34517 a b)
theorem p34528 : (c773 a b) = (c7747 a b) := tc_col a b (p34527 a b) (p14316 a b) (p34321 a b)
theorem p34529 : (c7747 a b) = (c773 a b) := tc_sym (p34528 a b)
theorem p34530 : (c3427 a b) = (c7437 a b) := tc_sym (p34526 a b)
theorem p34531 : (c3427 a b) * TCGen.eval a b TCGen.a = (c3471 a b) := tc_cong a b (p34530 a b) (p33019 a b) rfl
theorem p34532 : (c3471 a b) * TCGen.eval a b TCGen.A = (c3427 a b) := tc_inv a b (p34531 a b)
theorem p34533 : (c3427 a b) = (c7437 a b) := tc_sym (p34526 a b)
theorem p34534 : (c3426 a b) = (c5512 a b) := tc_col a b (p34533 a b) (p11066 a b) (p32933 a b)
theorem p34535 : (c5512 a b) = (c3426 a b) := tc_sym (p34534 a b)
theorem p34536 : (c3427 a b) = (c7437 a b) := tc_sym (p34526 a b)
theorem p34537 : (c3427 a b) * TCGen.eval a b TCGen.B = (c7423 a b) := tc_cong a b (p34536 a b) (p32934 a b) rfl
theorem p34538 : (c7423 a b) * TCGen.eval a b TCGen.b = (c3427 a b) := tc_inv a b (p34537 a b)
theorem p34539 : (c773 a b) = (c7747 a b) := tc_sym (p34529 a b)
theorem p34540 : (c3652 a b) = (c7746 a b) := tc_col a b (p34539 a b) (p34045 a b) (p34319 a b)
theorem p34541 : (c7746 a b) = (c3652 a b) := tc_sym (p34540 a b)
theorem p34542 : (c3426 a b) = (c5512 a b) := tc_sym (p34535 a b)
theorem p34543 : (c3426 a b) * TCGen.eval a b TCGen.A = (c3472 a b) := tc_cong a b (p34542 a b) (p21566 a b) rfl
theorem p34544 : (c3472 a b) * TCGen.eval a b TCGen.a = (c3426 a b) := tc_inv a b (p34543 a b)
theorem p34545 : (c3426 a b) = (c5512 a b) := tc_sym (p34535 a b)
theorem p34546 : (c3425 a b) = (c5513 a b) := tc_col a b (p34545 a b) (p11064 a b) (p21567 a b)
theorem p34547 : (c5513 a b) = (c3425 a b) := tc_sym (p34546 a b)
theorem p34548 : (c3426 a b) = (c5512 a b) := tc_sym (p34535 a b)
theorem p34549 : (c3426 a b) * TCGen.eval a b TCGen.B = (c7563 a b) := tc_cong a b (p34548 a b) (p33370 a b) rfl
theorem p34550 : (c7563 a b) * TCGen.eval a b TCGen.b = (c3426 a b) := tc_inv a b (p34549 a b)
theorem p34551 : (c3652 a b) = (c7746 a b) := tc_sym (p34541 a b)
theorem p34552 : (c4186 a b) = (c7745 a b) := tc_col a b (p34551 a b) (p34050 a b) (p34317 a b)
theorem p34553 : (c7745 a b) = (c4186 a b) := tc_sym (p34552 a b)
theorem p34554 : (c3425 a b) = (c5513 a b) := tc_sym (p34547 a b)
theorem p34555 : (c3425 a b) * TCGen.eval a b TCGen.a = (c7555 a b) := tc_cong a b (p34554 a b) (p33352 a b) rfl
theorem p34556 : (c7555 a b) * TCGen.eval a b TCGen.A = (c3425 a b) := tc_inv a b (p34555 a b)
theorem p34557 : (c3425 a b) = (c5513 a b) := tc_sym (p34547 a b)
theorem p34558 : (c1139 a b) = (c5514 a b) := tc_col a b (p34557 a b) (p15951 a b) (p21569 a b)
theorem p34559 : (c5514 a b) = (c1139 a b) := tc_sym (p34558 a b)
theorem p34560 : (c4186 a b) = (c7745 a b) := tc_sym (p34553 a b)
theorem p34561 : (c4186 a b) * TCGen.eval a b TCGen.A = (c7744 a b) := tc_cong a b (p34560 a b) (p34315 a b) rfl
theorem p34562 : (c7744 a b) * TCGen.eval a b TCGen.a = (c4186 a b) := tc_inv a b (p34561 a b)
theorem p34566 : (c1139 a b) = (c5514 a b) := tc_sym (p34559 a b)
theorem p34567 : (c4647 a b) = (c7428 a b) := tc_col a b (p34566 a b) (p16088 a b) (p33318 a b)
theorem p34568 : (c7428 a b) = (c4647 a b) := tc_sym (p34567 a b)
theorem p34569 : (c1139 a b) = (c5514 a b) := tc_sym (p34559 a b)
theorem p34570 : (c1140 a b) = (c5515 a b) := tc_col a b (p34569 a b) (p3368 a b) (p21571 a b)
theorem p34571 : (c5515 a b) = (c1140 a b) := tc_sym (p34570 a b)
theorem p34572 : (c4647 a b) = (c7428 a b) := tc_sym (p34568 a b)
theorem p34573 : (c4648 a b) = (c7468 a b) := tc_col a b (p34572 a b) (p16061 a b) (p33100 a b)
theorem p34574 : (c7468 a b) = (c4648 a b) := tc_sym (p34573 a b)
theorem p34575 : (c4647 a b) = (c7428 a b) := tc_sym (p34568 a b)
theorem p34576 : (c4647 a b) * TCGen.eval a b TCGen.A = (c7427 a b) := tc_cong a b (p34575 a b) (p32910 a b) rfl
theorem p34577 : (c7427 a b) * TCGen.eval a b TCGen.a = (c4647 a b) := tc_inv a b (p34576 a b)
theorem p34578 : (c4647 a b) = (c7428 a b) := tc_sym (p34568 a b)
theorem p34579 : (c2738 a b) = (c7429 a b) := tc_col a b (p34578 a b) (p16060 a b) (p32911 a b)
theorem p34580 : (c7429 a b) = (c2738 a b) := tc_sym (p34579 a b)
theorem p34581 : (c1140 a b) = (c5515 a b) := tc_sym (p34571 a b)
theorem p34582 : (c544 a b) = (c5516 a b) := tc_col a b (p34581 a b) (p3370 a b) (p21573 a b)
theorem p34583 : (c5516 a b) = (c544 a b) := tc_sym (p34582 a b)
theorem p34584 : (c4648 a b) = (c7468 a b) := tc_sym (p34574 a b)
theorem p34585 : (c4648 a b) * TCGen.eval a b TCGen.a = (c7469 a b) := tc_cong a b (p34584 a b) (p33102 a b) rfl
theorem p34586 : (c7469 a b) * TCGen.eval a b TCGen.A = (c4648 a b) := tc_inv a b (p34585 a b)
theorem p34587 : (c4648 a b) = (c7468 a b) := tc_sym (p34574 a b)
theorem p34588 : (c4648 a b) * TCGen.eval a b TCGen.B = (c7519 a b) := tc_cong a b (p34587 a b) (p33231 a b) rfl
theorem p34589 : (c7519 a b) * TCGen.eval a b TCGen.b = (c4648 a b) := tc_inv a b (p34588 a b)
theorem p34590 : (c2738 a b) = (c7429 a b) := tc_sym (p34580 a b)
theorem p34591 : (c383 a b) = (c7430 a b) := tc_col a b (p34590 a b) (p9072 a b) (p32913 a b)
theorem p34592 : (c7430 a b) = (c383 a b) := tc_sym (p34591 a b)
theorem p34593 : (c544 a b) = (c5516 a b) := tc_sym (p34583 a b)
theorem p34594 : (c545 a b) = (c5517 a b) := tc_col a b (p34593 a b) (p1595 a b) (p21575 a b)
theorem p34595 : (c5517 a b) = (c545 a b) := tc_sym (p34594 a b)
theorem p34596 : (c383 a b) = (c7430 a b) := tc_sym (p34592 a b)
theorem p34597 : (c382 a b) = (c7431 a b) := tc_col a b (p34596 a b) (p991 a b) (p32915 a b)
theorem p34598 : (c7431 a b) = (c382 a b) := tc_sym (p34597 a b)
theorem p34599 : (c545 a b) = (c5517 a b) := tc_sym (p34595 a b)
theorem p34600 : (c1062 a b) = (c5518 a b) := tc_col a b (p34599 a b) (p3150 a b) (p21577 a b)
theorem p34601 : (c5518 a b) = (c1062 a b) := tc_sym (p34600 a b)
theorem p34602 : (c382 a b) = (c7431 a b) := tc_sym (p34598 a b)
theorem p34603 : (c417 a b) = (c7432 a b) := tc_col a b (p34602 a b) (p1146 a b) (p32917 a b)
theorem p34604 : (c7432 a b) = (c417 a b) := tc_sym (p34603 a b)
theorem p34605 : (c1062 a b) = (c5518 a b) := tc_sym (p34601 a b)
theorem p34606 : (c1172 a b) = (c5519 a b) := tc_col a b (p34605 a b) (p3452 a b) (p21579 a b)
theorem p34607 : (c5519 a b) = (c1172 a b) := tc_sym (p34606 a b)
theorem p34608 : (c417 a b) = (c7432 a b) := tc_sym (p34604 a b)
theorem p34609 : (c1131 a b) = (c6036 a b) := tc_col a b (p34608 a b) (p15818 a b) (p32919 a b)
theorem p34610 : (c6036 a b) = (c1131 a b) := tc_sym (p34609 a b)
theorem p34611 : (c1172 a b) = (c5519 a b) := tc_sym (p34607 a b)
theorem p34612 : (c5356 a b) = (c2696 a b) := tc_col a b (p34611 a b) (p20582 a b) (p21581 a b)
theorem p34613 : (c2696 a b) = (c5356 a b) := tc_sym (p34612 a b)
theorem p34614 : (c5356 a b) = (c2696 a b) := tc_sym (p34613 a b)
theorem p34615 : (c1131 a b) = (c6036 a b) := tc_sym (p34610 a b)
theorem p34616 : (c4500 a b) = (c6107 a b) := tc_col a b (p34615 a b) (p15327 a b) (p24380 a b)
theorem p34617 : (c6107 a b) = (c4500 a b) := tc_sym (p34616 a b)
theorem p34618 : (c1131 a b) = (c6036 a b) := tc_sym (p34610 a b)
theorem p34619 : (c1804 a b) = (c2787 a b) := tc_col a b (p34618 a b) (p15814 a b) (p24189 a b)
theorem p34620 : (c2787 a b) = (c1804 a b) := tc_sym (p34619 a b)
theorem p34621 : (c1131 a b) = (c6036 a b) := tc_sym (p34610 a b)
theorem p34622 : (c1119 a b) = (c6011 a b) := tc_col a b (p34621 a b) (p15764 a b) (p24203 a b)
theorem p34623 : (c6011 a b) = (c1119 a b) := tc_sym (p34622 a b)
theorem p34624 : (c2696 a b) = (c5356 a b) := tc_sym (p34614 a b)
theorem p34625 : (c7569 a b) = (c5357 a b) := tc_col a b (p34624 a b) (p33385 a b) (p20584 a b)
theorem p34626 : (c5357 a b) = (c7569 a b) := tc_sym (p34625 a b)
theorem p34627 : (c7569 a b) = (c5357 a b) := tc_sym (p34626 a b)
theorem p34628 : (c2696 a b) = (c5356 a b) := tc_sym (p34614 a b)
theorem p34629 : (c2696 a b) * TCGen.eval a b TCGen.A = (c1172 a b) := tc_cong a b (p34628 a b) (p20583 a b) rfl
theorem p34630 : (c1172 a b) * TCGen.eval a b TCGen.a = (c2696 a b) := tc_inv a b (p34629 a b)
theorem p34631 : (c2696 a b) = (c5356 a b) := tc_sym (p34614 a b)
theorem p34632 : (c2693 a b) = (c5361 a b) := tc_col a b (p34631 a b) (p33053 a b) (p20606 a b)
theorem p34633 : (c5361 a b) = (c2693 a b) := tc_sym (p34632 a b)
theorem p34634 : (c4500 a b) = (c6107 a b) := tc_sym (p34617 a b)
theorem p34635 : (c4499 a b) = (c6106 a b) := tc_col a b (p34634 a b) (p15325 a b) (p24378 a b)
theorem p34636 : (c6106 a b) = (c4499 a b) := tc_sym (p34635 a b)
theorem p34640 : (c1804 a b) = (c2787 a b) := tc_sym (p34620 a b)
theorem p34641 : (c1805 a b) = (c2786 a b) := tc_col a b (p34640 a b) (p5587 a b) (p9206 a b)
theorem p34642 : (c2786 a b) = (c1805 a b) := tc_sym (p34641 a b)
theorem p34643 : (c1804 a b) = (c2787 a b) := tc_sym (p34620 a b)
theorem p34644 : (c1804 a b) * TCGen.eval a b TCGen.B = (c2670 a b) := tc_cong a b (p34643 a b) (p9207 a b) rfl
theorem p34645 : (c2670 a b) * TCGen.eval a b TCGen.b = (c1804 a b) := tc_inv a b (p34644 a b)
theorem p34646 : (c1119 a b) = (c6011 a b) := tc_sym (p34623 a b)
theorem p34647 : (c4637 a b) = (c5957 a b) := tc_col a b (p34646 a b) (p16025 a b) (p24095 a b)
theorem p34648 : (c5957 a b) = (c4637 a b) := tc_sym (p34647 a b)
theorem p34649 : (c1119 a b) = (c6011 a b) := tc_sym (p34623 a b)
theorem p34650 : (c1118 a b) = (c6038 a b) := tc_col a b (p34649 a b) (p3310 a b) (p24199 a b)
theorem p34651 : (c6038 a b) = (c1118 a b) := tc_sym (p34650 a b)
theorem p34652 : (c1119 a b) = (c6011 a b) := tc_sym (p34623 a b)
theorem p34653 : (c1120 a b) = (c6010 a b) := tc_col a b (p34652 a b) (p3311 a b) (p24094 a b)
theorem p34654 : (c6010 a b) = (c1120 a b) := tc_sym (p34653 a b)
theorem p34655 : (c5357 a b) = (c7569 a b) := tc_sym (p34627 a b)
theorem p34656 : (c5357 a b) * TCGen.eval a b TCGen.A = (c2696 a b) := tc_cong a b (p34655 a b) (p33384 a b) rfl
theorem p34658 : (c5357 a b) = (c7569 a b) := tc_sym (p34627 a b)
theorem p34659 : (c5358 a b) = (c7568 a b) := tc_col a b (p34658 a b) (p20586 a b) (p33383 a b)
theorem p34660 : (c7568 a b) = (c5358 a b) := tc_sym (p34659 a b)
theorem p34661 : (c2693 a b) = (c5361 a b) := tc_sym (p34633 a b)
theorem p34662 : (c2694 a b) = (c4448 a b) := tc_col a b (p34661 a b) (p8957 a b) (p20610 a b)
theorem p34663 : (c4448 a b) = (c2694 a b) := tc_sym (p34662 a b)
theorem p34664 : (c2693 a b) = (c5361 a b) := tc_sym (p34633 a b)
theorem p34665 : (c2693 a b) * TCGen.eval a b TCGen.A = (c5362 a b) := tc_cong a b (p34664 a b) (p20608 a b) rfl
theorem p34666 : (c5362 a b) * TCGen.eval a b TCGen.a = (c2693 a b) := tc_inv a b (p34665 a b)
theorem p34667 : (c4499 a b) = (c6106 a b) := tc_sym (p34636 a b)
theorem p34668 : (c4498 a b) = (c6105 a b) := tc_col a b (p34667 a b) (p15323 a b) (p24376 a b)
theorem p34669 : (c6105 a b) = (c4498 a b) := tc_sym (p34668 a b)
theorem p34670 : (c1805 a b) = (c2786 a b) := tc_sym (p34642 a b)
theorem p34671 : (c1806 a b) = (c2866 a b) := tc_col a b (p34670 a b) (p5589 a b) (p9432 a b)
theorem p34672 : (c2866 a b) = (c1806 a b) := tc_sym (p34671 a b)
theorem p34673 : (c1805 a b) = (c2786 a b) := tc_sym (p34642 a b)
theorem p34674 : (c1805 a b) * TCGen.eval a b TCGen.A = (c1924 a b) := tc_cong a b (p34673 a b) (p21457 a b) rfl
theorem p34675 : (c1924 a b) * TCGen.eval a b TCGen.a = (c1805 a b) := tc_inv a b (p34674 a b)
theorem p34676 : (c1805 a b) = (c2786 a b) := tc_sym (p34642 a b)
theorem p34677 : (c1805 a b) * TCGen.eval a b TCGen.b = (c2706 a b) := tc_cong a b (p34676 a b) (p9362 a b) rfl
theorem p34678 : (c2706 a b) * TCGen.eval a b TCGen.B = (c1805 a b) := tc_inv a b (p34677 a b)
theorem p34679 : (c4637 a b) = (c5957 a b) := tc_sym (p34648 a b)
theorem p34680 : (c4638 a b) = (c5958 a b) := tc_col a b (p34679 a b) (p16027 a b) (p23908 a b)
theorem p34681 : (c5958 a b) = (c4638 a b) := tc_sym (p34680 a b)
theorem p34682 : (c4637 a b) = (c5957 a b) := tc_sym (p34648 a b)
theorem p34683 : (c4637 a b) * TCGen.eval a b TCGen.b = (c2753 a b) := tc_cong a b (p34682 a b) (p23907 a b) rfl
theorem p34684 : (c2753 a b) * TCGen.eval a b TCGen.B = (c4637 a b) := tc_inv a b (p34683 a b)
theorem p34685 : (c4637 a b) = (c5957 a b) := tc_sym (p34648 a b)
theorem p34686 : (c4637 a b) * TCGen.eval a b TCGen.B = (c5984 a b) := tc_cong a b (p34685 a b) (p23968 a b) rfl
theorem p34687 : (c5984 a b) * TCGen.eval a b TCGen.b = (c4637 a b) := tc_inv a b (p34686 a b)
theorem p34688 : (c1118 a b) = (c6038 a b) := tc_sym (p34651 a b)
theorem p34689 : (c1117 a b) = (c6083 a b) := tc_col a b (p34688 a b) (p3308 a b) (p24314 a b)
theorem p34690 : (c6083 a b) = (c1117 a b) := tc_sym (p34689 a b)
theorem p34691 : (c1120 a b) = (c6010 a b) := tc_sym (p34654 a b)
theorem p34692 : (c2484 a b) = (c6009 a b) := tc_col a b (p34691 a b) (p15847 a b) (p24092 a b)
theorem p34693 : (c6009 a b) = (c2484 a b) := tc_sym (p34692 a b)
theorem p34694 : (c5358 a b) = (c7568 a b) := tc_sym (p34660 a b)
theorem p34695 : (c5358 a b) * TCGen.eval a b TCGen.A = (c7567 a b) := tc_cong a b (p34694 a b) (p33381 a b) rfl
theorem p34696 : (c7567 a b) * TCGen.eval a b TCGen.a = (c5358 a b) := tc_inv a b (p34695 a b)
theorem p34697 : (c2694 a b) = (c4448 a b) := tc_sym (p34663 a b)
theorem p34698 : (c7492 a b) = (c5367 a b) := tc_col a b (p34697 a b) (p33166 a b) (p20622 a b)
theorem p34699 : (c5367 a b) = (c7492 a b) := tc_sym (p34698 a b)
theorem p34700 : (c7492 a b) = (c5367 a b) := tc_sym (p34699 a b)
theorem p34701 : (c2694 a b) = (c4448 a b) := tc_sym (p34663 a b)
theorem p34702 : (c2695 a b) = (c4405 a b) := tc_col a b (p34701 a b) (p8959 a b) (p15197 a b)
theorem p34703 : (c4405 a b) = (c2695 a b) := tc_sym (p34702 a b)
theorem p34704 : (c2694 a b) = (c4448 a b) := tc_sym (p34663 a b)
theorem p34705 : (c2699 a b) = (c1107 a b) := tc_col a b (p34704 a b) (p33059 a b) (p20561 a b)
theorem p34706 : (c1107 a b) = (c2699 a b) := tc_sym (p34705 a b)
theorem p34707 : (c2699 a b) = (c1107 a b) := tc_sym (p34706 a b)
theorem p34708 : (c4498 a b) = (c6105 a b) := tc_sym (p34669 a b)
theorem p34709 : (c4498 a b) * TCGen.eval a b TCGen.B = (c6104 a b) := tc_cong a b (p34708 a b) (p24374 a b) rfl
theorem p34711 : (c1806 a b) = (c2866 a b) := tc_sym (p34672 a b)
theorem p34712 : (c1806 a b) * TCGen.eval a b TCGen.a = (c4801 a b) := tc_cong a b (p34711 a b) (p16547 a b) rfl
theorem p34713 : (c4801 a b) * TCGen.eval a b TCGen.A = (c1806 a b) := tc_inv a b (p34712 a b)
theorem p34714 : (c1806 a b) = (c2866 a b) := tc_sym (p34672 a b)
theorem p34715 : (c1807 a b) = (c2867 a b) := tc_col a b (p34714 a b) (p5591 a b) (p9434 a b)
theorem p34716 : (c2867 a b) = (c1807 a b) := tc_sym (p34715 a b)
theorem p34717 : (c4638 a b) = (c5958 a b) := tc_sym (p34681 a b)
theorem p34718 : (c4638 a b) * TCGen.eval a b TCGen.a = (c6076 a b) := tc_cong a b (p34717 a b) (p24292 a b) rfl
theorem p34720 : (c4638 a b) = (c5958 a b) := tc_sym (p34681 a b)
theorem p34721 : (c4639 a b) = (c5959 a b) := tc_col a b (p34720 a b) (p16029 a b) (p23910 a b)
theorem p34722 : (c5959 a b) = (c4639 a b) := tc_sym (p34721 a b)
theorem p34723 : (c4638 a b) = (c5958 a b) := tc_sym (p34681 a b)
theorem p34724 : (c4644 a b) = (c6023 a b) := tc_col a b (p34723 a b) (p16051 a b) (p24128 a b)
theorem p34725 : (c6023 a b) = (c4644 a b) := tc_sym (p34724 a b)
theorem p34726 : (c1117 a b) = (c6083 a b) := tc_sym (p34690 a b)
theorem p34727 : (c1116 a b) = (c6082 a b) := tc_col a b (p34726 a b) (p3306 a b) (p24312 a b)
theorem p34728 : (c6082 a b) = (c1116 a b) := tc_sym (p34727 a b)
theorem p34729 : (c2484 a b) = (c6009 a b) := tc_sym (p34693 a b)
theorem p34730 : (c2829 a b) = (c6008 a b) := tc_col a b (p34729 a b) (p18449 a b) (p24090 a b)
theorem p34731 : (c6008 a b) = (c2829 a b) := tc_sym (p34730 a b)
theorem p34732 : (c5367 a b) = (c7492 a b) := tc_sym (p34700 a b)
theorem p34733 : (c5367 a b) * TCGen.eval a b TCGen.A = (c2694 a b) := tc_cong a b (p34732 a b) (p33167 a b) rfl
theorem p34734 : (c2694 a b) * TCGen.eval a b TCGen.a = (c5367 a b) := tc_inv a b (p34733 a b)
theorem p34735 : (c5367 a b) = (c7492 a b) := tc_sym (p34700 a b)
theorem p34736 : (c5368 a b) = (c7493 a b) := tc_col a b (p34735 a b) (p20624 a b) (p33168 a b)
theorem p34737 : (c7493 a b) = (c5368 a b) := tc_sym (p34736 a b)
theorem p34738 : (c2695 a b) = (c4405 a b) := tc_sym (p34703 a b)
theorem p34739 : (c5884 a b) = (c4406 a b) := tc_col a b (p34738 a b) (p23496 a b) (p15060 a b)
theorem p34740 : (c4406 a b) = (c5884 a b) := tc_sym (p34739 a b)
theorem p34741 : (c5884 a b) = (c4406 a b) := tc_sym (p34740 a b)
theorem p34742 : (c2695 a b) = (c4405 a b) := tc_sym (p34703 a b)
theorem p34743 : (c3515 a b) = (c4404 a b) := tc_col a b (p34742 a b) (p11398 a b) (p15059 a b)
theorem p34744 : (c4404 a b) = (c3515 a b) := tc_sym (p34743 a b)
theorem p34745 : (c2695 a b) = (c4405 a b) := tc_sym (p34703 a b)
theorem p34746 : (c2654 a b) = (c4446 a b) := tc_col a b (p34745 a b) (p8961 a b) (p15190 a b)
theorem p34747 : (c4446 a b) = (c2654 a b) := tc_sym (p34746 a b)
theorem p34748 : (c1107 a b) = (c2699 a b) := tc_sym (p34707 a b)
theorem p34749 : (c1028 a b) = (c5849 a b) := tc_col a b (p34748 a b) (p20557 a b) (p23384 a b)
theorem p34750 : (c5849 a b) = (c1028 a b) := tc_sym (p34749 a b)
theorem p34751 : (c1107 a b) = (c2699 a b) := tc_sym (p34707 a b)
theorem p34752 : (c1094 a b) = (c1715 a b) := tc_col a b (p34751 a b) (p20244 a b) (p23337 a b)
theorem p34753 : (c1715 a b) = (c1094 a b) := tc_sym (p34752 a b)
theorem p34754 : (c1107 a b) = (c2699 a b) := tc_sym (p34707 a b)
theorem p34755 : (c1107 a b) * TCGen.eval a b TCGen.b = (c2694 a b) := tc_cong a b (p34754 a b) (p33058 a b) rfl
theorem p34756 : (c2694 a b) * TCGen.eval a b TCGen.B = (c1107 a b) := tc_inv a b (p34755 a b)
theorem p34757 : (c1107 a b) * TCGen.eval a b TCGen.B = (c2654 a b) := tc_cong a b rfl (p20563 a b) (p34747 a b)
theorem p34758 : (c2654 a b) * TCGen.eval a b TCGen.b = (c1107 a b) := tc_inv a b (p34757 a b)
theorem p34759 : (c1807 a b) = (c2867 a b) := tc_sym (p34716 a b)
theorem p34760 : (c1807 a b) * TCGen.eval a b TCGen.a = (c2868 a b) := tc_cong a b (p34759 a b) (p9436 a b) rfl
theorem p34761 : (c2868 a b) * TCGen.eval a b TCGen.A = (c1807 a b) := tc_inv a b (p34760 a b)
theorem p34762 : (c4639 a b) = (c5959 a b) := tc_sym (p34722 a b)
theorem p34763 : (c4639 a b) * TCGen.eval a b TCGen.a = (c5960 a b) := tc_cong a b (p34762 a b) (p23912 a b) rfl
theorem p34765 : (c4639 a b) = (c5959 a b) := tc_sym (p34722 a b)
theorem p34766 : (c7069 a b) = (c7705 a b) := tc_col a b (p34765 a b) (p28215 a b) (p33909 a b)
theorem p34767 : (c7705 a b) = (c7069 a b) := tc_sym (p34766 a b)
theorem p34768 : (c4639 a b) = (c5959 a b) := tc_sym (p34722 a b)
theorem p34769 : (c4640 a b) = (c6075 a b) := tc_col a b (p34768 a b) (p16031 a b) (p24288 a b)
theorem p34770 : (c6075 a b) = (c4640 a b) := tc_sym (p34769 a b)
theorem p34771 : (c4644 a b) = (c6023 a b) := tc_sym (p34725 a b)
theorem p34772 : (c4644 a b) * TCGen.eval a b TCGen.a = (c2099 a b) := tc_cong a b (p34771 a b) (p24130 a b) rfl
theorem p34773 : (c2099 a b) * TCGen.eval a b TCGen.A = (c4644 a b) := tc_inv a b (p34772 a b)
theorem p34774 : (c4644 a b) = (c6023 a b) := tc_sym (p34725 a b)
theorem p34775 : (c4644 a b) * TCGen.eval a b TCGen.A = (c6177 a b) := tc_cong a b (p34774 a b) (p24575 a b) rfl
theorem p34777 : (c1116 a b) = (c6082 a b) := tc_sym (p34728 a b)
theorem p34778 : (c1116 a b) * TCGen.eval a b TCGen.A = (c6081 a b) := tc_cong a b (p34777 a b) (p24310 a b) rfl
theorem p34779 : (c6081 a b) * TCGen.eval a b TCGen.a = (c1116 a b) := tc_inv a b (p34778 a b)
theorem p34780 : (c2829 a b) = (c6008 a b) := tc_sym (p34731 a b)
theorem p34781 : (c3219 a b) = (c6007 a b) := tc_col a b (p34780 a b) (p18465 a b) (p24088 a b)
theorem p34782 : (c6007 a b) = (c3219 a b) := tc_sym (p34781 a b)
theorem p34783 : (c5368 a b) = (c7493 a b) := tc_sym (p34737 a b)
theorem p34784 : (c5368 a b) * TCGen.eval a b TCGen.a = (c7494 a b) := tc_cong a b (p34783 a b) (p33170 a b) rfl
theorem p34785 : (c7494 a b) * TCGen.eval a b TCGen.A = (c5368 a b) := tc_inv a b (p34784 a b)
theorem p34786 : (c4406 a b) = (c5884 a b) := tc_sym (p34741 a b)
theorem p34787 : (c4406 a b) * TCGen.eval a b TCGen.a = (c7444 a b) := tc_cong a b (p34786 a b) (p32952 a b) rfl
theorem p34788 : (c7444 a b) * TCGen.eval a b TCGen.A = (c4406 a b) := tc_inv a b (p34787 a b)
theorem p34789 : (c4406 a b) = (c5884 a b) := tc_sym (p34741 a b)
theorem p34790 : (c4406 a b) * TCGen.eval a b TCGen.A = (c2695 a b) := tc_cong a b (p34789 a b) (p23497 a b) rfl
theorem p34792 : (c4406 a b) = (c5884 a b) := tc_sym (p34741 a b)
theorem p34793 : (c4407 a b) = (c5885 a b) := tc_col a b (p34792 a b) (p15062 a b) (p23498 a b)
theorem p34794 : (c5885 a b) = (c4407 a b) := tc_sym (p34793 a b)
theorem p34795 : (c4406 a b) = (c5884 a b) := tc_sym (p34741 a b)
theorem p34796 : (c3726 a b) = (c7612 a b) := tc_col a b (p34795 a b) (p32000 a b) (p33546 a b)
theorem p34797 : (c7612 a b) = (c3726 a b) := tc_sym (p34796 a b)
theorem p34798 : (c3515 a b) = (c4404 a b) := tc_sym (p34744 a b)
theorem p34799 : (c7444 a b) = (c4445 a b) := tc_col a b (p34798 a b) (p33015 a b) (p15173 a b)
theorem p34800 : (c4445 a b) = (c7444 a b) := tc_sym (p34799 a b)
theorem p34801 : (c7444 a b) = (c4445 a b) := tc_sym (p34800 a b)
theorem p34802 : (c3515 a b) = (c4404 a b) := tc_sym (p34744 a b)
theorem p34803 : (c3514 a b) = (c4307 a b) := tc_col a b (p34802 a b) (p11396 a b) (p15182 a b)
theorem p34804 : (c4307 a b) = (c3514 a b) := tc_sym (p34803 a b)
theorem p34805 : (c3515 a b) = (c4404 a b) := tc_sym (p34744 a b)
theorem p34806 : (c292 a b) = (c4383 a b) := tc_col a b (p34805 a b) (p32733 a b) (p15057 a b)
theorem p34807 : (c4383 a b) = (c292 a b) := tc_sym (p34806 a b)
theorem p34808 : (c2654 a b) = (c4446 a b) := tc_sym (p34747 a b)
theorem p34809 : (c319 a b) = (c5372 a b) := tc_col a b (p34808 a b) (p8808 a b) (p20634 a b)
theorem p34810 : (c5372 a b) = (c319 a b) := tc_sym (p34809 a b)
theorem p34811 : (c1107 a b) * TCGen.eval a b TCGen.B = (c2654 a b) := tc_inv a b (p34758 a b)
theorem p34812 : (c1028 a b) = (c5849 a b) := tc_sym (p34750 a b)
theorem p34813 : (c960 a b) = (c5900 a b) := tc_col a b (p34812 a b) (p3059 a b) (p32791 a b)
theorem p34814 : (c5900 a b) = (c960 a b) := tc_sym (p34813 a b)
theorem p34815 : (c1028 a b) = (c5849 a b) := tc_sym (p34750 a b)
theorem p34816 : (c1090 a b) = (c5876 a b) := tc_col a b (p34815 a b) (p15556 a b) (p23478 a b)
theorem p34817 : (c5876 a b) = (c1090 a b) := tc_sym (p34816 a b)
theorem p34818 : (c1094 a b) = (c1715 a b) := tc_sym (p34753 a b)
theorem p34819 : (c960 a b) = (c5867 a b) := tc_col a b (p34818 a b) (p3231 a b) (p23455 a b)
theorem p34820 : (c5867 a b) = (c960 a b) := tc_sym (p34819 a b)
theorem p34821 : (c1094 a b) = (c1715 a b) := tc_sym (p34753 a b)
theorem p34822 : (c1094 a b) * TCGen.eval a b TCGen.b = (c1658 a b) := tc_cong a b (p34821 a b) (p5331 a b) rfl
theorem p34823 : (c1658 a b) * TCGen.eval a b TCGen.B = (c1094 a b) := tc_inv a b (p34822 a b)
theorem p34824 : (c1094 a b) = (c1715 a b) := tc_sym (p34753 a b)
theorem p34825 : (c1094 a b) * TCGen.eval a b TCGen.B = (c1712 a b) := tc_cong a b (p34824 a b) (p33069 a b) rfl
theorem p34826 : (c1712 a b) * TCGen.eval a b TCGen.b = (c1094 a b) := tc_inv a b (p34825 a b)
theorem p34827 : (c7069 a b) = (c7705 a b) := tc_sym (p34767 a b)
theorem p34828 : (c7068 a b) = (c7704 a b) := tc_col a b (p34827 a b) (p28213 a b) (p33907 a b)
theorem p34829 : (c7704 a b) = (c7068 a b) := tc_sym (p34828 a b)
theorem p34830 : (c4640 a b) = (c6075 a b) := tc_sym (p34770 a b)
theorem p34831 : (c4641 a b) = (c6189 a b) := tc_col a b (p34830 a b) (p16033 a b) (p24604 a b)
theorem p34832 : (c6189 a b) = (c4641 a b) := tc_sym (p34831 a b)
theorem p34833 : (c3219 a b) = (c6007 a b) := tc_sym (p34782 a b)
theorem p34834 : (c3218 a b) = (c6006 a b) := tc_col a b (p34833 a b) (p10490 a b) (p24086 a b)
theorem p34835 : (c6006 a b) = (c3218 a b) := tc_sym (p34834 a b)
theorem p34836 : (c4407 a b) = (c5885 a b) := tc_sym (p34794 a b)
theorem p34837 : (c4407 a b) * TCGen.eval a b TCGen.A = (c5886 a b) := tc_cong a b (p34836 a b) (p23500 a b) rfl
theorem p34839 : (c4407 a b) = (c5885 a b) := tc_sym (p34794 a b)
theorem p34840 : (c4408 a b) = (c7622 a b) := tc_col a b (p34839 a b) (p15064 a b) (p33578 a b)
theorem p34841 : (c7622 a b) = (c4408 a b) := tc_sym (p34840 a b)
theorem p34842 : (c3726 a b) = (c7612 a b) := tc_sym (p34797 a b)
theorem p34843 : (c3727 a b) = (c7611 a b) := tc_col a b (p34842 a b) (p12342 a b) (p33544 a b)
theorem p34844 : (c7611 a b) = (c3727 a b) := tc_sym (p34843 a b)
theorem p34845 : (c4445 a b) = (c7444 a b) := tc_sym (p34801 a b)
theorem p34846 : (c4445 a b) * TCGen.eval a b TCGen.a = (c3515 a b) := tc_cong a b (p34845 a b) (p33016 a b) rfl
theorem p34848 : (c4445 a b) = (c7444 a b) := tc_sym (p34801 a b)
theorem p34849 : (c4445 a b) * TCGen.eval a b TCGen.A = (c4406 a b) := tc_cong a b (p34848 a b) (p34788 a b) rfl
theorem p34851 : (c4445 a b) = (c7444 a b) := tc_sym (p34801 a b)
theorem p34852 : (c4445 a b) * TCGen.eval a b TCGen.b = (c7486 a b) := tc_cong a b (p34851 a b) (p33153 a b) rfl
theorem p34853 : (c7486 a b) * TCGen.eval a b TCGen.B = (c4445 a b) := tc_inv a b (p34852 a b)
theorem p34854 : (c4445 a b) = (c7444 a b) := tc_sym (p34801 a b)
theorem p34855 : (c4445 a b) * TCGen.eval a b TCGen.B = (c7503 a b) := tc_cong a b (p34854 a b) (p33192 a b) rfl
theorem p34857 : (c3514 a b) = (c4307 a b) := tc_sym (p34804 a b)
theorem p34858 : (c7464 a b) = (c1798 a b) := tc_col a b (p34857 a b) (p33086 a b) (p14986 a b)
theorem p34859 : (c1798 a b) = (c7464 a b) := tc_sym (p34858 a b)
theorem p34860 : (c7464 a b) = (c1798 a b) := tc_sym (p34859 a b)
theorem p34861 : (c3514 a b) = (c4307 a b) := tc_sym (p34804 a b)
theorem p34862 : (c3513 a b) = (c4306 a b) := tc_col a b (p34861 a b) (p11394 a b) (p14743 a b)
theorem p34863 : (c4306 a b) = (c3513 a b) := tc_sym (p34862 a b)
theorem p34864 : (c3514 a b) = (c4307 a b) := tc_sym (p34804 a b)
theorem p34865 : (c293 a b) = (c4259 a b) := tc_col a b (p34864 a b) (p33033 a b) (p14744 a b)
theorem p34866 : (c4259 a b) = (c293 a b) := tc_sym (p34865 a b)
theorem p34867 : (c292 a b) = (c4383 a b) := tc_sym (p34807 a b)
theorem p34868 : (c7423 a b) = (c4384 a b) := tc_col a b (p34867 a b) (p33009 a b) (p14976 a b)
theorem p34869 : (c4384 a b) = (c7423 a b) := tc_sym (p34868 a b)
theorem p34870 : (c7423 a b) = (c4384 a b) := tc_sym (p34869 a b)
theorem p34871 : (c292 a b) = (c4383 a b) := tc_sym (p34807 a b)
theorem p34872 : (c291 a b) = (c4401 a b) := tc_col a b (p34871 a b) (p773 a b) (p15048 a b)
theorem p34873 : (c4401 a b) = (c291 a b) := tc_sym (p34872 a b)
theorem p34874 : (c319 a b) = (c5372 a b) := tc_sym (p34810 a b)
theorem p34875 : (c289 a b) = (c5373 a b) := tc_col a b (p34874 a b) (p835 a b) (p20636 a b)
theorem p34876 : (c5373 a b) = (c289 a b) := tc_sym (p34875 a b)
theorem p34877 : (c960 a b) = (c5900 a b) := tc_sym (p34814 a b)
theorem p34878 : (c1094 a b) = (c5901 a b) := tc_col a b (p34877 a b) (p3230 a b) (p23674 a b)
theorem p34879 : (c5901 a b) = (c1094 a b) := tc_sym (p34878 a b)
theorem p34880 : (c1090 a b) = (c5876 a b) := tc_sym (p34817 a b)
theorem p34881 : (c4552 a b) = (c5877 a b) := tc_col a b (p34880 a b) (p15498 a b) (p23480 a b)
theorem p34882 : (c5877 a b) = (c4552 a b) := tc_sym (p34881 a b)
theorem p34883 : (c960 a b) = (c5867 a b) := tc_sym (p34820 a b)
theorem p34884 : (c959 a b) = (c5920 a b) := tc_col a b (p34883 a b) (p2886 a b) (p23725 a b)
theorem p34885 : (c5920 a b) = (c959 a b) := tc_sym (p34884 a b)
theorem p34886 : (c7068 a b) = (c7704 a b) := tc_sym (p34829 a b)
theorem p34887 : (c7068 a b) * TCGen.eval a b TCGen.b = (c7703 a b) := tc_cong a b (p34886 a b) (p33905 a b) rfl
theorem p34888 : (c7703 a b) * TCGen.eval a b TCGen.B = (c7068 a b) := tc_inv a b (p34887 a b)
theorem p34889 : (c4641 a b) = (c6189 a b) := tc_sym (p34832 a b)
theorem p34890 : (c5307 a b) = (c6190 a b) := tc_col a b (p34889 a b) (p21147 a b) (p24606 a b)
theorem p34891 : (c6190 a b) = (c5307 a b) := tc_sym (p34890 a b)
theorem p34892 : (c3218 a b) = (c6006 a b) := tc_sym (p34835 a b)
theorem p34893 : (c3218 a b) * TCGen.eval a b TCGen.a = (c5853 a b) := tc_cong a b (p34892 a b) (p24084 a b) rfl
theorem p34894 : (c5853 a b) * TCGen.eval a b TCGen.A = (c3218 a b) := tc_inv a b (p34893 a b)
theorem p34895 : (c3218 a b) = (c6006 a b) := tc_sym (p34835 a b)
theorem p34896 : (c3218 a b) * TCGen.eval a b TCGen.b = (c6069 a b) := tc_cong a b (p34895 a b) (p30821 a b) rfl
theorem p34897 : (c6069 a b) * TCGen.eval a b TCGen.B = (c3218 a b) := tc_inv a b (p34896 a b)
theorem p34898 : (c4408 a b) = (c7622 a b) := tc_sym (p34841 a b)
theorem p34899 : (c4408 a b) * TCGen.eval a b TCGen.A = (c7621 a b) := tc_cong a b (p34898 a b) (p33576 a b) rfl
theorem p34900 : (c7621 a b) * TCGen.eval a b TCGen.a = (c4408 a b) := tc_inv a b (p34899 a b)
theorem p34901 : (c3727 a b) = (c7611 a b) := tc_sym (p34844 a b)
theorem p34902 : (c3727 a b) * TCGen.eval a b TCGen.A = (c7610 a b) := tc_cong a b (p34901 a b) (p33542 a b) rfl
theorem p34903 : (c7610 a b) * TCGen.eval a b TCGen.a = (c3727 a b) := tc_inv a b (p34902 a b)
theorem p34904 : (c1798 a b) = (c7464 a b) := tc_sym (p34860 a b)
theorem p34905 : (c1799 a b) = (c7538 a b) := tc_col a b (p34904 a b) (p5573 a b) (p34479 a b)
theorem p34906 : (c7538 a b) = (c1799 a b) := tc_sym (p34905 a b)
theorem p34907 : (c1798 a b) = (c7464 a b) := tc_sym (p34860 a b)
theorem p34908 : (c1798 a b) * TCGen.eval a b TCGen.A = (c3514 a b) := tc_cong a b (p34907 a b) (p33087 a b) rfl
theorem p34909 : (c3514 a b) * TCGen.eval a b TCGen.a = (c1798 a b) := tc_inv a b (p34908 a b)
theorem p34910 : (c1798 a b) = (c7464 a b) := tc_sym (p34860 a b)
theorem p34911 : (c4501 a b) = (c7465 a b) := tc_col a b (p34910 a b) (p15328 a b) (p33088 a b)
theorem p34912 : (c7465 a b) = (c4501 a b) := tc_sym (p34911 a b)
theorem p34913 : (c1798 a b) = (c7464 a b) := tc_sym (p34860 a b)
theorem p34914 : (c1797 a b) = (c7467 a b) := tc_col a b (p34913 a b) (p5572 a b) (p33094 a b)
theorem p34915 : (c7467 a b) = (c1797 a b) := tc_sym (p34914 a b)
theorem p34916 : (c3513 a b) * TCGen.eval a b TCGen.A = (c1799 a b) := tc_cong a b rfl (p33305 a b) (p34906 a b)
theorem p34917 : (c1799 a b) * TCGen.eval a b TCGen.a = (c3513 a b) := tc_inv a b (p34916 a b)
theorem p34918 : (c3513 a b) = (c4306 a b) := tc_sym (p34863 a b)
theorem p34919 : (c3512 a b) = (c4460 a b) := tc_col a b (p34918 a b) (p11392 a b) (p15227 a b)
theorem p34920 : (c4460 a b) = (c3512 a b) := tc_sym (p34919 a b)
theorem p34921 : (c293 a b) = (c4259 a b) := tc_sym (p34866 a b)
theorem p34922 : (c294 a b) = (c4232 a b) := tc_col a b (p34921 a b) (p776 a b) (p14629 a b)
theorem p34923 : (c4232 a b) = (c294 a b) := tc_sym (p34922 a b)
theorem p34924 : (c293 a b) = (c4259 a b) := tc_sym (p34866 a b)
theorem p34925 : (c7460 a b) = (c101 a b) := tc_col a b (p34924 a b) (p32997 a b) (p14960 a b)
theorem p34926 : (c101 a b) = (c7460 a b) := tc_sym (p34925 a b)
theorem p34927 : (c7460 a b) = (c101 a b) := tc_sym (p34926 a b)
theorem p34928 : (c4384 a b) = (c7423 a b) := tc_sym (p34870 a b)
theorem p34929 : (c4385 a b) = (c7419 a b) := tc_col a b (p34928 a b) (p14978 a b) (p32893 a b)
theorem p34930 : (c7419 a b) = (c4385 a b) := tc_sym (p34929 a b)
theorem p34931 : (c4384 a b) = (c7423 a b) := tc_sym (p34870 a b)
theorem p34932 : (c4384 a b) * TCGen.eval a b TCGen.A = (c292 a b) := tc_cong a b (p34931 a b) (p33010 a b) rfl
theorem p34933 : (c292 a b) * TCGen.eval a b TCGen.a = (c4384 a b) := tc_inv a b (p34932 a b)
theorem p34934 : (c4384 a b) = (c7423 a b) := tc_sym (p34870 a b)
theorem p34935 : (c4402 a b) = (c3427 a b) := tc_col a b (p34934 a b) (p15050 a b) (p34538 a b)
theorem p34936 : (c3427 a b) = (c4402 a b) := tc_sym (p34935 a b)
theorem p34937 : (c4402 a b) = (c3427 a b) := tc_sym (p34936 a b)
theorem p34938 : (c4384 a b) = (c7423 a b) := tc_sym (p34870 a b)
theorem p34939 : (c4479 a b) = (c7461 a b) := tc_col a b (p34938 a b) (p15278 a b) (p33021 a b)
theorem p34940 : (c7461 a b) = (c4479 a b) := tc_sym (p34939 a b)
theorem p34946 : (c291 a b) = (c4401 a b) := tc_sym (p34873 a b)
theorem p34947 : (c2686 a b) = (c4470 a b) := tc_col a b (p34946 a b) (p8905 a b) (p15262 a b)
theorem p34948 : (c4470 a b) = (c2686 a b) := tc_sym (p34947 a b)
theorem p34949 : (c291 a b) = (c4401 a b) := tc_sym (p34873 a b)
theorem p34950 : (c290 a b) = (c4494 a b) := tc_col a b (p34949 a b) (p771 a b) (p15312 a b)
theorem p34951 : (c4494 a b) = (c290 a b) := tc_sym (p34950 a b)
theorem p34952 : (c289 a b) = (c5373 a b) := tc_sym (p34876 a b)
theorem p34953 : (c389 a b) = (c5374 a b) := tc_col a b (p34952 a b) (p1005 a b) (p20638 a b)
theorem p34954 : (c5374 a b) = (c389 a b) := tc_sym (p34953 a b)
theorem p34955 : (c1094 a b) = (c5901 a b) := tc_sym (p34879 a b)
theorem p34956 : (c1658 a b) = (c5902 a b) := tc_col a b (p34955 a b) (p34822 a b) (p23676 a b)
theorem p34957 : (c5902 a b) = (c1658 a b) := tc_sym (p34956 a b)
theorem p34958 : (c4552 a b) = (c5877 a b) := tc_sym (p34882 a b)
theorem p34959 : (c4551 a b) = (c5878 a b) := tc_col a b (p34958 a b) (p15496 a b) (p23482 a b)
theorem p34960 : (c5878 a b) = (c4551 a b) := tc_sym (p34959 a b)
theorem p34961 : (c959 a b) = (c5920 a b) := tc_sym (p34885 a b)
theorem p34962 : (c5363 a b) = (c5919 a b) := tc_col a b (p34961 a b) (p20612 a b) (p23723 a b)
theorem p34963 : (c5919 a b) = (c5363 a b) := tc_sym (p34962 a b)
theorem p34964 : (c5307 a b) = (c6190 a b) := tc_sym (p34891 a b)
theorem p34965 : (c5223 a b) = (c6191 a b) := tc_col a b (p34964 a b) (p30889 a b) (p24608 a b)
theorem p34966 : (c6191 a b) = (c5223 a b) := tc_sym (p34965 a b)
theorem p34967 : (c3513 a b) * TCGen.eval a b TCGen.A = (c1799 a b) := tc_inv a b (p34917 a b)
theorem p34968 : (c1799 a b) = (c7538 a b) := tc_sym (p34906 a b)
theorem p34969 : (c1799 a b) * TCGen.eval a b TCGen.b = (c7545 a b) := tc_cong a b (p34968 a b) (p33331 a b) rfl
theorem p34970 : (c7545 a b) * TCGen.eval a b TCGen.B = (c1799 a b) := tc_inv a b (p34969 a b)
theorem p34971 : (c1799 a b) = (c7538 a b) := tc_sym (p34906 a b)
theorem p34972 : (c1800 a b) = (c7537 a b) := tc_col a b (p34971 a b) (p5575 a b) (p33303 a b)
theorem p34973 : (c7537 a b) = (c1800 a b) := tc_sym (p34972 a b)
theorem p34974 : (c4501 a b) = (c7465 a b) := tc_sym (p34912 a b)
theorem p34975 : (c4502 a b) = (c7466 a b) := tc_col a b (p34974 a b) (p15330 a b) (p33090 a b)
theorem p34976 : (c7466 a b) = (c4502 a b) := tc_sym (p34975 a b)
theorem p34977 : (c1797 a b) = (c7467 a b) := tc_sym (p34915 a b)
theorem p34978 : (c1796 a b) = (c7599 a b) := tc_col a b (p34977 a b) (p5570 a b) (p34511 a b)
theorem p34979 : (c7599 a b) = (c1796 a b) := tc_sym (p34978 a b)
theorem p34980 : (c1797 a b) = (c7467 a b) := tc_sym (p34915 a b)
theorem p34981 : (c4511 a b) = (c7466 a b) := tc_col a b (p34980 a b) (p15352 a b) (p33096 a b)
theorem p34982 : (c4511 a b) = (c4502 a b) := tc_trans (p34981 a b) (p34976 a b)
theorem p34983 : (c4502 a b) = (c4511 a b) := tc_sym (p34982 a b)
theorem p34984 : (c4511 a b) = (c4502 a b) := tc_sym (p34983 a b)
theorem p34985 : (c3512 a b) = (c4460 a b) := tc_sym (p34920 a b)
theorem p34986 : (c5685 a b) = (c4557 a b) := tc_col a b (p34985 a b) (p34444 a b) (p15510 a b)
theorem p34987 : (c4557 a b) = (c5685 a b) := tc_sym (p34986 a b)
theorem p34988 : (c5685 a b) = (c4557 a b) := tc_sym (p34987 a b)
theorem p34989 : (c3512 a b) = (c4460 a b) := tc_sym (p34920 a b)
theorem p34990 : (c3358 a b) = (c4458 a b) := tc_col a b (p34989 a b) (p11390 a b) (p15225 a b)
theorem p34991 : (c4458 a b) = (c3358 a b) := tc_sym (p34990 a b)
theorem p34992 : (c294 a b) = (c4232 a b) := tc_sym (p34923 a b)
theorem p34993 : (c7477 a b) = (c100 a b) := tc_col a b (p34992 a b) (p33432 a b) (p14468 a b)
theorem p34994 : (c100 a b) = (c7477 a b) := tc_sym (p34993 a b)
theorem p34995 : (c7477 a b) = (c100 a b) := tc_sym (p34994 a b)
theorem p34996 : (c294 a b) = (c4232 a b) := tc_sym (p34923 a b)
theorem p34997 : (c295 a b) = (c4231 a b) := tc_col a b (p34996 a b) (p778 a b) (p14467 a b)
theorem p34998 : (c4231 a b) = (c295 a b) := tc_sym (p34997 a b)
theorem p34999 : (c294 a b) = (c4232 a b) := tc_sym (p34923 a b)
theorem p35000 : (c6262 a b) = (c4257 a b) := tc_col a b (p34999 a b) (p33017 a b) (p14631 a b)
theorem p35001 : (c4257 a b) = (c6262 a b) := tc_sym (p35000 a b)
theorem p35002 : (c6262 a b) = (c4257 a b) := tc_sym (p35001 a b)
theorem p35003 : (c101 a b) = (c7460 a b) := tc_sym (p34927 a b)
theorem p35004 : (c101 a b) * TCGen.eval a b TCGen.a = (c293 a b) := tc_cong a b (p35003 a b) (p32996 a b) rfl
theorem p35005 : (c293 a b) * TCGen.eval a b TCGen.A = (c101 a b) := tc_inv a b (p35004 a b)
theorem p35006 : (c101 a b) = (c7460 a b) := tc_sym (p34927 a b)
theorem p35007 : (c102 a b) = (c7459 a b) := tc_col a b (p35006 a b) (p259 a b) (p32995 a b)
theorem p35008 : (c7459 a b) = (c102 a b) := tc_sym (p35007 a b)
theorem p35009 : (c101 a b) = (c7460 a b) := tc_sym (p34927 a b)
theorem p35010 : (c1072 a b) = (c7475 a b) := tc_col a b (p35009 a b) (p14507 a b) (p33130 a b)
theorem p35011 : (c7475 a b) = (c1072 a b) := tc_sym (p35010 a b)
theorem p35012 : (c4385 a b) = (c7419 a b) := tc_sym (p34930 a b)
theorem p35013 : (c4385 a b) * TCGen.eval a b TCGen.a = (c291 a b) := tc_cong a b (p35012 a b) (p32741 a b) rfl
theorem p35014 : (c291 a b) * TCGen.eval a b TCGen.A = (c4385 a b) := tc_inv a b (p35013 a b)
theorem p35015 : (c4385 a b) = (c7419 a b) := tc_sym (p34930 a b)
theorem p35016 : (c4386 a b) = (c1436 a b) := tc_col a b (p35015 a b) (p14980 a b) (p32895 a b)
theorem p35017 : (c1436 a b) = (c4386 a b) := tc_sym (p35016 a b)
theorem p35018 : (c4386 a b) = (c1436 a b) := tc_sym (p35017 a b)
theorem p35019 : (c4385 a b) = (c7419 a b) := tc_sym (p34930 a b)
theorem p35020 : (c4385 a b) * TCGen.eval a b TCGen.B = (c7427 a b) := tc_cong a b (p35019 a b) (p32907 a b) rfl
theorem p35021 : (c7427 a b) * TCGen.eval a b TCGen.b = (c4385 a b) := tc_inv a b (p35020 a b)
theorem p35022 : (c3427 a b) = (c4402 a b) := tc_sym (p34937 a b)
theorem p35023 : (c3471 a b) = (c4360 a b) := tc_col a b (p35022 a b) (p34531 a b) (p15054 a b)
theorem p35024 : (c4360 a b) = (c3471 a b) := tc_sym (p35023 a b)
theorem p35028 : (c3427 a b) = (c4402 a b) := tc_sym (p34937 a b)
theorem p35029 : (c3428 a b) = (c4506 a b) := tc_col a b (p35028 a b) (p11067 a b) (p21506 a b)
theorem p35030 : (c4506 a b) = (c3428 a b) := tc_sym (p35029 a b)
theorem p35031 : (c3427 a b) = (c4402 a b) := tc_sym (p34937 a b)
theorem p35032 : (c3427 a b) * TCGen.eval a b TCGen.B = (c4384 a b) := tc_cong a b (p35031 a b) (p15051 a b) rfl
theorem p35033 : (c4384 a b) * TCGen.eval a b TCGen.b = (c3427 a b) := tc_inv a b (p35032 a b)
theorem p35034 : (c4479 a b) = (c7461 a b) := tc_sym (p34940 a b)
theorem p35035 : (c4480 a b) = (c7462 a b) := tc_col a b (p35034 a b) (p15280 a b) (p33023 a b)
theorem p35036 : (c7462 a b) = (c4480 a b) := tc_sym (p35035 a b)
theorem p35037 : (c4479 a b) = (c7461 a b) := tc_sym (p34940 a b)
theorem p35038 : (c4479 a b) * TCGen.eval a b TCGen.A = (c7483 a b) := tc_cong a b (p35037 a b) (p33144 a b) rfl
theorem p35039 : (c7483 a b) * TCGen.eval a b TCGen.a = (c4479 a b) := tc_inv a b (p35038 a b)
theorem p35040 : (c4479 a b) * TCGen.eval a b TCGen.B = (c3428 a b) := tc_cong a b rfl (p15340 a b) (p35030 a b)
theorem p35041 : (c3428 a b) * TCGen.eval a b TCGen.b = (c4479 a b) := tc_inv a b (p35040 a b)
theorem p35042 : (c2686 a b) = (c4470 a b) := tc_sym (p34948 a b)
theorem p35043 : (c5852 a b) = (c4488 a b) := tc_col a b (p35042 a b) (p23416 a b) (p15298 a b)
theorem p35044 : (c4488 a b) = (c5852 a b) := tc_sym (p35043 a b)
theorem p35045 : (c5852 a b) = (c4488 a b) := tc_sym (p35044 a b)
theorem p35046 : (c2686 a b) = (c4470 a b) := tc_sym (p34948 a b)
theorem p35047 : (c6264 a b) = (c4468 a b) := tc_col a b (p35046 a b) (p24818 a b) (p15249 a b)
theorem p35048 : (c4468 a b) = (c6264 a b) := tc_sym (p35047 a b)
theorem p35049 : (c6264 a b) = (c4468 a b) := tc_sym (p35048 a b)
theorem p35050 : (c290 a b) = (c4494 a b) := tc_sym (p34951 a b)
theorem p35051 : (c2664 a b) = (c4495 a b) := tc_col a b (p35050 a b) (p29006 a b) (p15314 a b)
theorem p35052 : (c4495 a b) = (c2664 a b) := tc_sym (p35051 a b)
theorem p35053 : (c389 a b) = (c5374 a b) := tc_sym (p34954 a b)
theorem p35054 : (c1088 a b) = (c5375 a b) := tc_col a b (p35053 a b) (p8851 a b) (p20640 a b)
theorem p35055 : (c5375 a b) = (c1088 a b) := tc_sym (p35054 a b)
theorem p35056 : (c1658 a b) = (c5902 a b) := tc_sym (p34957 a b)
theorem p35057 : (c1659 a b) = (c3921 a b) := tc_col a b (p35056 a b) (p5146 a b) (p23678 a b)
theorem p35058 : (c3921 a b) = (c1659 a b) := tc_sym (p35057 a b)
theorem p35059 : (c4551 a b) = (c5878 a b) := tc_sym (p34960 a b)
theorem p35060 : (c4551 a b) * TCGen.eval a b TCGen.a = (c5879 a b) := tc_cong a b (p35059 a b) (p23484 a b) rfl
theorem p35061 : (c5879 a b) * TCGen.eval a b TCGen.A = (c4551 a b) := tc_inv a b (p35060 a b)
theorem p35062 : (c5363 a b) = (c5919 a b) := tc_sym (p34963 a b)
theorem p35063 : (c5363 a b) * TCGen.eval a b TCGen.B = (c5918 a b) := tc_cong a b (p35062 a b) (p23721 a b) rfl
theorem p35064 : (c5918 a b) * TCGen.eval a b TCGen.b = (c5363 a b) := tc_inv a b (p35063 a b)
theorem p35065 : (c5223 a b) = (c6191 a b) := tc_sym (p34966 a b)
theorem p35066 : (c5222 a b) = (c6192 a b) := tc_col a b (p35065 a b) (p18882 a b) (p24610 a b)
theorem p35067 : (c6192 a b) = (c5222 a b) := tc_sym (p35066 a b)
theorem p35071 : (c1800 a b) = (c7537 a b) := tc_sym (p34973 a b)
theorem p35072 : (c1800 a b) * TCGen.eval a b TCGen.B = (c7536 a b) := tc_cong a b (p35071 a b) (p33301 a b) rfl
theorem p35073 : (c7536 a b) * TCGen.eval a b TCGen.b = (c1800 a b) := tc_inv a b (p35072 a b)
theorem p35074 : (c4502 a b) = (c7466 a b) := tc_sym (p34976 a b)
theorem p35075 : (c4502 a b) * TCGen.eval a b TCGen.a = (c1832 a b) := tc_cong a b (p35074 a b) (p33092 a b) rfl
theorem p35076 : (c1832 a b) * TCGen.eval a b TCGen.A = (c4502 a b) := tc_inv a b (p35075 a b)
theorem p35080 : (c1796 a b) = (c7599 a b) := tc_sym (p34979 a b)
theorem p35081 : (c1815 a b) = (c7629 a b) := tc_col a b (p35080 a b) (p5611 a b) (p34513 a b)
theorem p35082 : (c7629 a b) = (c1815 a b) := tc_sym (p35081 a b)
theorem p35083 : (c4502 a b) = (c4511 a b) := tc_sym (p34984 a b)
theorem p35084 : (c4503 a b) = (c1797 a b) := tc_col a b (p35083 a b) (p15332 a b) (p15353 a b)
theorem p35085 : (c1797 a b) = (c4503 a b) := tc_sym (p35084 a b)
theorem p35086 : (c4503 a b) = (c1797 a b) := tc_sym (p35085 a b)
theorem p35087 : (c4557 a b) = (c5685 a b) := tc_sym (p34988 a b)
theorem p35088 : (c4557 a b) * TCGen.eval a b TCGen.a = (c3576 a b) := tc_cong a b (p35087 a b) (p22580 a b) rfl
theorem p35089 : (c3576 a b) * TCGen.eval a b TCGen.A = (c4557 a b) := tc_inv a b (p35088 a b)
theorem p35090 : (c4557 a b) = (c5685 a b) := tc_sym (p34988 a b)
theorem p35091 : (c4557 a b) * TCGen.eval a b TCGen.A = (c3512 a b) := tc_cong a b (p35090 a b) (p34445 a b) rfl
theorem p35092 : (c3512 a b) * TCGen.eval a b TCGen.a = (c4557 a b) := tc_inv a b (p35091 a b)
theorem p35093 : (c4557 a b) = (c5685 a b) := tc_sym (p34988 a b)
theorem p35094 : (c4557 a b) * TCGen.eval a b TCGen.b = (c7106 a b) := tc_cong a b (p35093 a b) (p34457 a b) rfl
theorem p35095 : (c7106 a b) * TCGen.eval a b TCGen.B = (c4557 a b) := tc_inv a b (p35094 a b)
theorem p35096 : (c4557 a b) = (c5685 a b) := tc_sym (p34988 a b)
theorem p35097 : (c4556 a b) = (c3797 a b) := tc_col a b (p35096 a b) (p15508 a b) (p34441 a b)
theorem p35098 : (c3797 a b) = (c4556 a b) := tc_sym (p35097 a b)
theorem p35099 : (c4556 a b) = (c3797 a b) := tc_sym (p35098 a b)
theorem p35103 : (c3358 a b) = (c4458 a b) := tc_sym (p34991 a b)
theorem p35104 : (c296 a b) = (c4230 a b) := tc_col a b (p35103 a b) (p10843 a b) (p15221 a b)
theorem p35105 : (c4230 a b) = (c296 a b) := tc_sym (p35104 a b)
theorem p35106 : (c100 a b) = (c7477 a b) := tc_sym (p34995 a b)
theorem p35107 : (c100 a b) * TCGen.eval a b TCGen.A = (c294 a b) := tc_cong a b (p35106 a b) (p33433 a b) rfl
theorem p35108 : (c294 a b) * TCGen.eval a b TCGen.a = (c100 a b) := tc_inv a b (p35107 a b)
theorem p35109 : (c100 a b) = (c7477 a b) := tc_sym (p34995 a b)
theorem p35110 : (c99 a b) = (c7584 a b) := tc_col a b (p35109 a b) (p256 a b) (p33447 a b)
theorem p35111 : (c7584 a b) = (c99 a b) := tc_sym (p35110 a b)
theorem p35112 : (c100 a b) = (c7477 a b) := tc_sym (p34995 a b)
theorem p35113 : (c509 a b) = (c7518 a b) := tc_col a b (p35112 a b) (p14528 a b) (p33230 a b)
theorem p35114 : (c7518 a b) = (c509 a b) := tc_sym (p35113 a b)
theorem p35115 : (c295 a b) = (c4231 a b) := tc_sym (p34998 a b)
theorem p35116 : (c7097 a b) = (c4457 a b) := tc_col a b (p35115 a b) (p33807 a b) (p15218 a b)
theorem p35117 : (c4457 a b) = (c7097 a b) := tc_sym (p35116 a b)
theorem p35118 : (c7097 a b) = (c4457 a b) := tc_sym (p35117 a b)
theorem p35119 : (c295 a b) = (c4231 a b) := tc_sym (p34998 a b)
theorem p35120 : (c6261 a b) = (c4377 a b) := tc_col a b (p35119 a b) (p33472 a b) (p14934 a b)
theorem p35121 : (c4377 a b) = (c6261 a b) := tc_sym (p35120 a b)
theorem p35122 : (c6261 a b) = (c4377 a b) := tc_sym (p35121 a b)
theorem p35123 : (c4257 a b) = (c6262 a b) := tc_sym (p35002 a b)
theorem p35124 : (c4378 a b) = (c6263 a b) := tc_col a b (p35123 a b) (p14935 a b) (p24813 a b)
theorem p35125 : (c6263 a b) = (c4378 a b) := tc_sym (p35124 a b)
theorem p35126 : (c4257 a b) = (c6262 a b) := tc_sym (p35002 a b)
theorem p35127 : (c3165 a b) = (c7526 a b) := tc_col a b (p35126 a b) (p14618 a b) (p33443 a b)
theorem p35128 : (c7526 a b) = (c3165 a b) := tc_sym (p35127 a b)
theorem p35129 : (c4257 a b) = (c6262 a b) := tc_sym (p35002 a b)
theorem p35130 : (c4257 a b) * TCGen.eval a b TCGen.b = (c294 a b) := tc_cong a b (p35129 a b) (p33018 a b) rfl
theorem p35131 : (c294 a b) * TCGen.eval a b TCGen.B = (c4257 a b) := tc_inv a b (p35130 a b)
theorem p35132 : (c4257 a b) = (c6262 a b) := tc_sym (p35002 a b)
theorem p35133 : (c4380 a b) = (c6261 a b) := tc_col a b (p35132 a b) (p14941 a b) (p24812 a b)
theorem p35134 : (c4380 a b) = (c4377 a b) := tc_trans (p35133 a b) (p35122 a b)
theorem p35135 : (c4377 a b) = (c4380 a b) := tc_sym (p35134 a b)
theorem p35136 : (c4380 a b) = (c4377 a b) := tc_sym (p35135 a b)
theorem p35143 : (c102 a b) = (c7459 a b) := tc_sym (p35008 a b)
theorem p35144 : (c1071 a b) = (c7578 a b) := tc_col a b (p35143 a b) (p14999 a b) (p33407 a b)
theorem p35145 : (c7578 a b) = (c1071 a b) := tc_sym (p35144 a b)
theorem p35146 : (c1072 a b) = (c7475 a b) := tc_sym (p35011 a b)
theorem p35147 : (c1073 a b) = (c7579 a b) := tc_col a b (p35146 a b) (p3180 a b) (p33408 a b)
theorem p35148 : (c7579 a b) = (c1073 a b) := tc_sym (p35147 a b)
theorem p35149 : (c1072 a b) = (c7475 a b) := tc_sym (p35011 a b)
theorem p35150 : (c4323 a b) = (c3470 a b) := tc_col a b (p35149 a b) (p14970 a b) (p33117 a b)
theorem p35151 : (c3470 a b) = (c4323 a b) := tc_sym (p35150 a b)
theorem p35152 : (c4323 a b) = (c3470 a b) := tc_sym (p35151 a b)
theorem p35153 : (c1072 a b) = (c7475 a b) := tc_sym (p35011 a b)
theorem p35154 : (c1071 a b) = (c7581 a b) := tc_col a b (p35153 a b) (p3179 a b) (p33414 a b)
theorem p35155 : (c7581 a b) = (c1071 a b) := tc_sym (p35154 a b)
theorem p35156 : (c1436 a b) = (c4386 a b) := tc_sym (p35018 a b)
theorem p35157 : (c1437 a b) = (c4387 a b) := tc_col a b (p35156 a b) (p4312 a b) (p14982 a b)
theorem p35158 : (c4387 a b) = (c1437 a b) := tc_sym (p35157 a b)
theorem p35159 : (c1436 a b) = (c4386 a b) := tc_sym (p35018 a b)
theorem p35160 : (c1436 a b) * TCGen.eval a b TCGen.B = (c4385 a b) := tc_cong a b (p35159 a b) (p14981 a b) rfl
theorem p35161 : (c4385 a b) * TCGen.eval a b TCGen.b = (c1436 a b) := tc_inv a b (p35160 a b)
theorem p35162 : (c3471 a b) = (c4360 a b) := tc_sym (p35024 a b)
theorem p35163 : (c3472 a b) = (c4359 a b) := tc_col a b (p35162 a b) (p11195 a b) (p14892 a b)
theorem p35164 : (c4359 a b) = (c3472 a b) := tc_sym (p35163 a b)
theorem p35165 : (c3471 a b) = (c4360 a b) := tc_sym (p35024 a b)
theorem p35166 : (c7546 a b) = (c4509 a b) := tc_col a b (p35165 a b) (p33332 a b) (p21492 a b)
theorem p35167 : (c4509 a b) = (c7546 a b) := tc_sym (p35166 a b)
theorem p35168 : (c7546 a b) = (c4509 a b) := tc_sym (p35167 a b)
theorem p35169 : (c4479 a b) * TCGen.eval a b TCGen.B = (c3428 a b) := tc_inv a b (p35041 a b)
theorem p35170 : (c4480 a b) = (c7462 a b) := tc_sym (p35036 a b)
theorem p35171 : (c4480 a b) * TCGen.eval a b TCGen.a = (c7463 a b) := tc_cong a b (p35170 a b) (p33025 a b) rfl
theorem p35172 : (c7463 a b) * TCGen.eval a b TCGen.A = (c4480 a b) := tc_inv a b (p35171 a b)
theorem p35173 : (c4480 a b) = (c7462 a b) := tc_sym (p35036 a b)
theorem p35174 : (c4481 a b) = (c7570 a b) := tc_col a b (p35173 a b) (p15282 a b) (p33386 a b)
theorem p35175 : (c7570 a b) = (c4481 a b) := tc_sym (p35174 a b)
theorem p35176 : (c4480 a b) = (c7462 a b) := tc_sym (p35036 a b)
theorem p35177 : (c4480 a b) * TCGen.eval a b TCGen.B = (c7484 a b) := tc_cong a b (p35176 a b) (p33146 a b) rfl
theorem p35178 : (c7484 a b) * TCGen.eval a b TCGen.b = (c4480 a b) := tc_inv a b (p35177 a b)
theorem p35179 : (c4488 a b) = (c5852 a b) := tc_sym (p35045 a b)
theorem p35180 : (c4488 a b) * TCGen.eval a b TCGen.a = (c7522 a b) := tc_cong a b (p35179 a b) (p33258 a b) rfl
theorem p35181 : (c7522 a b) * TCGen.eval a b TCGen.A = (c4488 a b) := tc_inv a b (p35180 a b)
theorem p35182 : (c4488 a b) = (c5852 a b) := tc_sym (p35045 a b)
theorem p35183 : (c4488 a b) * TCGen.eval a b TCGen.A = (c2686 a b) := tc_cong a b (p35182 a b) (p23417 a b) rfl
theorem p35184 : (c2686 a b) * TCGen.eval a b TCGen.a = (c4488 a b) := tc_inv a b (p35183 a b)
theorem p35185 : (c4488 a b) = (c5852 a b) := tc_sym (p35045 a b)
theorem p35186 : (c4489 a b) = (c5853 a b) := tc_col a b (p35185 a b) (p15300 a b) (p23418 a b)
theorem p35187 : (c5853 a b) = (c4489 a b) := tc_sym (p35186 a b)
theorem p35188 : (c4488 a b) = (c5852 a b) := tc_sym (p35045 a b)
theorem p35189 : (c4488 a b) * TCGen.eval a b TCGen.B = (c5855 a b) := tc_cong a b (p35188 a b) (p23424 a b) rfl
theorem p35190 : (c5855 a b) * TCGen.eval a b TCGen.b = (c4488 a b) := tc_inv a b (p35189 a b)
theorem p35191 : (c4468 a b) = (c6264 a b) := tc_sym (p35049 a b)
theorem p35192 : (c4468 a b) * TCGen.eval a b TCGen.a = (c2686 a b) := tc_cong a b (p35191 a b) (p24817 a b) rfl
theorem p35193 : (c2686 a b) * TCGen.eval a b TCGen.A = (c4468 a b) := tc_inv a b (p35192 a b)
theorem p35194 : (c4468 a b) = (c6264 a b) := tc_sym (p35049 a b)
theorem p35195 : (c4469 a b) = (c7447 a b) := tc_col a b (p35194 a b) (p15246 a b) (p32963 a b)
theorem p35196 : (c7447 a b) = (c4469 a b) := tc_sym (p35195 a b)
theorem p35197 : (c4468 a b) = (c6264 a b) := tc_sym (p35049 a b)
theorem p35198 : (c4468 a b) * TCGen.eval a b TCGen.B = (c7441 a b) := tc_cong a b (p35197 a b) (p32945 a b) rfl
theorem p35199 : (c7441 a b) * TCGen.eval a b TCGen.b = (c4468 a b) := tc_inv a b (p35198 a b)
theorem p35200 : (c2664 a b) = (c4495 a b) := tc_sym (p35052 a b)
theorem p35201 : (c4607 a b) = (c4496 a b) := tc_col a b (p35200 a b) (p20020 a b) (p15316 a b)
theorem p35202 : (c4496 a b) = (c4607 a b) := tc_sym (p35201 a b)
theorem p35203 : (c4607 a b) = (c4496 a b) := tc_sym (p35202 a b)
theorem p35204 : (c1088 a b) = (c5375 a b) := tc_sym (p35055 a b)
theorem p35205 : (c2364 a b) = (c5376 a b) := tc_col a b (p35204 a b) (p18083 a b) (p20642 a b)
theorem p35206 : (c5376 a b) = (c2364 a b) := tc_sym (p35205 a b)
theorem p35207 : (c1659 a b) = (c3921 a b) := tc_sym (p35058 a b)
theorem p35208 : (c1659 a b) * TCGen.eval a b TCGen.a = (c1204 a b) := tc_cong a b (p35207 a b) (p12927 a b) rfl
theorem p35209 : (c1204 a b) * TCGen.eval a b TCGen.A = (c1659 a b) := tc_inv a b (p35208 a b)
theorem p35210 : (c1659 a b) = (c3921 a b) := tc_sym (p35058 a b)
theorem p35211 : (c1660 a b) = (c3926 a b) := tc_col a b (p35210 a b) (p5148 a b) (p12940 a b)
theorem p35212 : (c3926 a b) = (c1660 a b) := tc_sym (p35211 a b)
theorem p35213 : (c1659 a b) = (c3921 a b) := tc_sym (p35058 a b)
theorem p35214 : (c1671 a b) = (c3920 a b) := tc_col a b (p35213 a b) (p5318 a b) (p12926 a b)
theorem p35215 : (c3920 a b) = (c1671 a b) := tc_sym (p35214 a b)
theorem p35216 : (c5222 a b) = (c6192 a b) := tc_sym (p35067 a b)
theorem p35217 : (c5222 a b) * TCGen.eval a b TCGen.a = (c6193 a b) := tc_cong a b (p35216 a b) (p24612 a b) rfl
theorem p35219 : (c5222 a b) = (c6192 a b) := tc_sym (p35067 a b)
theorem p35220 : (c5222 a b) * TCGen.eval a b TCGen.B = (c7683 a b) := tc_cong a b (p35219 a b) (p33749 a b) rfl
theorem p35221 : (c7683 a b) * TCGen.eval a b TCGen.b = (c5222 a b) := tc_inv a b (p35220 a b)
theorem p35228 : (c1815 a b) = (c7629 a b) := tc_sym (p35082 a b)
theorem p35229 : (c1815 a b) * TCGen.eval a b TCGen.a = (c7628 a b) := tc_cong a b (p35228 a b) (p33592 a b) rfl
theorem p35230 : (c7628 a b) * TCGen.eval a b TCGen.A = (c1815 a b) := tc_inv a b (p35229 a b)
theorem p35231 : (c1797 a b) = (c4503 a b) := tc_sym (p35086 a b)
theorem p35232 : (c4025 a b) = (c4504 a b) := tc_col a b (p35231 a b) (p17932 a b) (p15334 a b)
theorem p35233 : (c4504 a b) = (c4025 a b) := tc_sym (p35232 a b)
theorem p35234 : (c1797 a b) = (c4503 a b) := tc_sym (p35086 a b)
theorem p35235 : (c1797 a b) * TCGen.eval a b TCGen.B = (c4502 a b) := tc_cong a b (p35234 a b) (p15333 a b) rfl
theorem p35236 : (c4502 a b) * TCGen.eval a b TCGen.b = (c1797 a b) := tc_inv a b (p35235 a b)
theorem p35237 : (c3797 a b) = (c4556 a b) := tc_sym (p35099 a b)
theorem p35238 : (c3798 a b) = (c3742 a b) := tc_col a b (p35237 a b) (p12523 a b) (p32488 a b)
theorem p35239 : (c3742 a b) = (c3798 a b) := tc_sym (p35238 a b)
theorem p35240 : (c3798 a b) = (c3742 a b) := tc_sym (p35239 a b)
theorem p35241 : (c3797 a b) = (c4556 a b) := tc_sym (p35099 a b)
theorem p35242 : (c3797 a b) * TCGen.eval a b TCGen.b = (c4557 a b) := tc_cong a b (p35241 a b) (p15507 a b) rfl
theorem p35243 : (c4557 a b) * TCGen.eval a b TCGen.B = (c3797 a b) := tc_inv a b (p35242 a b)
theorem p35244 : (c296 a b) = (c4230 a b) := tc_sym (p35105 a b)
theorem p35245 : (c5677 a b) = (c4394 a b) := tc_col a b (p35244 a b) (p22500 a b) (p15030 a b)
theorem p35246 : (c4394 a b) = (c5677 a b) := tc_sym (p35245 a b)
theorem p35247 : (c5677 a b) = (c4394 a b) := tc_sym (p35246 a b)
theorem p35248 : (c296 a b) = (c4230 a b) := tc_sym (p35105 a b)
theorem p35249 : (c297 a b) = (c4229 a b) := tc_col a b (p35248 a b) (p782 a b) (p14463 a b)
theorem p35250 : (c4229 a b) = (c297 a b) := tc_sym (p35249 a b)
theorem p35251 : (c99 a b) = (c7584 a b) := tc_sym (p35111 a b)
theorem p35252 : (c4156 a b) = (c7585 a b) := tc_col a b (p35251 a b) (p14499 a b) (p33449 a b)
theorem p35253 : (c7585 a b) = (c4156 a b) := tc_sym (p35252 a b)
theorem p35254 : (c99 a b) = (c7584 a b) := tc_sym (p35111 a b)
theorem p35255 : (c98 a b) = (c7602 a b) := tc_col a b (p35254 a b) (p254 a b) (p33521 a b)
theorem p35256 : (c7602 a b) = (c98 a b) := tc_sym (p35255 a b)
theorem p35257 : (c99 a b) = (c7584 a b) := tc_sym (p35111 a b)
theorem p35258 : (c510 a b) = (c7605 a b) := tc_col a b (p35257 a b) (p14163 a b) (p33529 a b)
theorem p35259 : (c7605 a b) = (c510 a b) := tc_sym (p35258 a b)
theorem p35260 : (c509 a b) = (c7518 a b) := tc_sym (p35114 a b)
theorem p35261 : (c4245 a b) = (c1538 a b) := tc_col a b (p35260 a b) (p14585 a b) (p33459 a b)
theorem p35262 : (c1538 a b) = (c4245 a b) := tc_sym (p35261 a b)
theorem p35263 : (c4245 a b) = (c1538 a b) := tc_sym (p35262 a b)
theorem p35264 : (c509 a b) = (c7518 a b) := tc_sym (p35114 a b)
theorem p35265 : (c508 a b) = (c7517 a b) := tc_col a b (p35264 a b) (p1430 a b) (p33228 a b)
theorem p35266 : (c7517 a b) = (c508 a b) := tc_sym (p35265 a b)
theorem p35267 : (c4457 a b) = (c7097 a b) := tc_sym (p35118 a b)
theorem p35268 : (c4457 a b) * TCGen.eval a b TCGen.a = (c295 a b) := tc_cong a b (p35267 a b) (p33806 a b) rfl
theorem p35270 : (c4457 a b) = (c7097 a b) := tc_sym (p35118 a b)
theorem p35271 : (c4457 a b) * TCGen.eval a b TCGen.A = (c4394 a b) := tc_cong a b (p35270 a b) (p28287 a b) (p35247 a b)
theorem p35272 : (c4457 a b) = (c4395 a b) := tc_col_i a b (p35271 a b) (p15032 a b) rfl
theorem p35273 : (c4395 a b) = (c4457 a b) := tc_sym (p35272 a b)
theorem p35274 : (c4457 a b) = (c4395 a b) := tc_sym (p35273 a b)
theorem p35275 : (c7097 a b) = (c4395 a b) := tc_trans (p35118 a b) (p35274 a b)
theorem p35276 : (c4395 a b) = (c7097 a b) := tc_sym (p35275 a b)
theorem p35277 : (c4457 a b) = (c7097 a b) := tc_trans (p35274 a b) (p35276 a b)
theorem p35278 : (c4457 a b) * TCGen.eval a b TCGen.b = (c2869 a b) := tc_cong a b (p35277 a b) (p34246 a b) rfl
theorem p35280 : (c4395 a b) = (c7097 a b) := tc_sym (p35275 a b)
theorem p35281 : (c4457 a b) = (c7097 a b) := tc_trans (p35274 a b) (p35280 a b)
theorem p35282 : (c4457 a b) * TCGen.eval a b TCGen.B = (c7631 a b) := tc_cong a b (p35281 a b) (p33815 a b) rfl
theorem p35284 : (c4377 a b) = (c6261 a b) := tc_sym (p35122 a b)
theorem p35285 : (c4461 a b) = (c5961 a b) := tc_col a b (p35284 a b) (p15228 a b) (p33838 a b)
theorem p35286 : (c5961 a b) = (c4461 a b) := tc_sym (p35285 a b)
theorem p35287 : (c4377 a b) = (c6261 a b) := tc_sym (p35122 a b)
theorem p35288 : (c4377 a b) * TCGen.eval a b TCGen.A = (c1343 a b) := tc_cong a b (p35287 a b) (p24810 a b) rfl
theorem p35289 : (c1343 a b) * TCGen.eval a b TCGen.a = (c4377 a b) := tc_inv a b (p35288 a b)
theorem p35290 : (c4377 a b) = (c6261 a b) := tc_sym (p35122 a b)
theorem p35291 : (c4377 a b) * TCGen.eval a b TCGen.B = (c295 a b) := tc_cong a b (p35290 a b) (p33471 a b) rfl
theorem p35292 : (c295 a b) * TCGen.eval a b TCGen.b = (c4377 a b) := tc_inv a b (p35291 a b)
theorem p35296 : (c4378 a b) = (c6263 a b) := tc_sym (p35125 a b)
theorem p35297 : (c4378 a b) * TCGen.eval a b TCGen.b = (c7440 a b) := tc_cong a b (p35296 a b) (p33485 a b) rfl
theorem p35298 : (c7440 a b) * TCGen.eval a b TCGen.B = (c4378 a b) := tc_inv a b (p35297 a b)
theorem p35299 : (c3165 a b) = (c7526 a b) := tc_sym (p35128 a b)
theorem p35300 : (c3164 a b) = (c7525 a b) := tc_col a b (p35299 a b) (p10316 a b) (p33267 a b)
theorem p35301 : (c7525 a b) = (c3164 a b) := tc_sym (p35300 a b)
theorem p35302 : (c3165 a b) = (c7526 a b) := tc_sym (p35128 a b)
theorem p35303 : (c4381 a b) = (c7697 a b) := tc_col a b (p35302 a b) (p14944 a b) (p33783 a b)
theorem p35304 : (c7697 a b) = (c4381 a b) := tc_sym (p35303 a b)
theorem p35305 : (c3165 a b) = (c7526 a b) := tc_sym (p35128 a b)
theorem p35306 : (c3166 a b) = (c7561 a b) := tc_col a b (p35305 a b) (p10317 a b) (p33445 a b)
theorem p35307 : (c7561 a b) = (c3166 a b) := tc_sym (p35306 a b)
theorem p35308 : (c4377 a b) = (c4380 a b) := tc_sym (p35136 a b)
theorem p35309 : (c4461 a b) = (c4473 a b) := tc_col a b (p35308 a b) (p15228 a b) (p15264 a b)
theorem p35310 : (c4473 a b) = (c4461 a b) := tc_sym (p35309 a b)
theorem p35311 : (c4377 a b) = (c4380 a b) := tc_sym (p35136 a b)
theorem p35312 : (c4376 a b) = (c4257 a b) := tc_col a b (p35311 a b) (p14932 a b) (p14942 a b)
theorem p35313 : (c4257 a b) = (c4376 a b) := tc_sym (p35312 a b)
theorem p35314 : (c4376 a b) = (c4257 a b) := tc_sym (p35313 a b)
theorem p35324 : (c1071 a b) = (c7578 a b) := tc_sym (p35145 a b)
theorem p35325 : (c4389 a b) = (c7659 a b) := tc_col a b (p35324 a b) (p15016 a b) (p33682 a b)
theorem p35326 : (c7659 a b) = (c4389 a b) := tc_sym (p35325 a b)
theorem p35330 : (c1073 a b) = (c7579 a b) := tc_sym (p35148 a b)
theorem p35331 : (c4305 a b) = (c3469 a b) := tc_col a b (p35330 a b) (p14737 a b) (p33519 a b)
theorem p35332 : (c3469 a b) = (c4305 a b) := tc_sym (p35331 a b)
theorem p35333 : (c4305 a b) = (c3469 a b) := tc_sym (p35332 a b)
theorem p35337 : (c3470 a b) = (c4323 a b) := tc_sym (p35152 a b)
theorem p35338 : (c3470 a b) * TCGen.eval a b TCGen.a = (c1072 a b) := tc_cong a b (p35337 a b) (p14969 a b) rfl
theorem p35339 : (c1072 a b) * TCGen.eval a b TCGen.A = (c3470 a b) := tc_inv a b (p35338 a b)
theorem p35340 : (c3470 a b) = (c4323 a b) := tc_sym (p35152 a b)
theorem p35341 : (c7582 a b) = (c4510 a b) := tc_col a b (p35340 a b) (p33417 a b) (p15351 a b)
theorem p35342 : (c4510 a b) = (c7582 a b) := tc_sym (p35341 a b)
theorem p35343 : (c7582 a b) = (c4510 a b) := tc_sym (p35342 a b)
theorem p35344 : (c1071 a b) = (c7581 a b) := tc_sym (p35155 a b)
theorem p35345 : (c4389 a b) = (c7669 a b) := tc_col a b (p35344 a b) (p15016 a b) (p33714 a b)
theorem p35346 : (c7669 a b) = (c4389 a b) := tc_sym (p35345 a b)
theorem p35347 : (c1437 a b) = (c4387 a b) := tc_sym (p35158 a b)
theorem p35348 : (c1540 a b) = (c4335 a b) := tc_col a b (p35347 a b) (p33098 a b) (p14984 a b)
theorem p35349 : (c4335 a b) = (c1540 a b) := tc_sym (p35348 a b)
theorem p35350 : (c3472 a b) = (c4359 a b) := tc_sym (p35164 a b)
theorem p35351 : (c5136 a b) = (c4358 a b) := tc_col a b (p35350 a b) (p29134 a b) (p14890 a b)
theorem p35352 : (c4358 a b) = (c5136 a b) := tc_sym (p35351 a b)
theorem p35353 : (c5136 a b) = (c4358 a b) := tc_sym (p35352 a b)
theorem p35354 : (c4509 a b) = (c7546 a b) := tc_sym (p35168 a b)
theorem p35355 : (c4509 a b) * TCGen.eval a b TCGen.a = (c7547 a b) := tc_cong a b (p35354 a b) (p33334 a b) rfl
theorem p35356 : (c7547 a b) * TCGen.eval a b TCGen.A = (c4509 a b) := tc_inv a b (p35355 a b)
theorem p35357 : (c4509 a b) = (c7546 a b) := tc_sym (p35168 a b)
theorem p35358 : (c4509 a b) * TCGen.eval a b TCGen.b = (c3471 a b) := tc_cong a b (p35357 a b) (p33333 a b) rfl
theorem p35359 : (c3471 a b) * TCGen.eval a b TCGen.B = (c4509 a b) := tc_inv a b (p35358 a b)
theorem p35363 : (c4481 a b) = (c7570 a b) := tc_sym (p35175 a b)
theorem p35364 : (c4481 a b) * TCGen.eval a b TCGen.b = (c7571 a b) := tc_cong a b (p35363 a b) (p33388 a b) rfl
theorem p35365 : (c7571 a b) * TCGen.eval a b TCGen.B = (c4481 a b) := tc_inv a b (p35364 a b)
theorem p35366 : (c4489 a b) = (c5853 a b) := tc_sym (p35187 a b)
theorem p35367 : (c4490 a b) = (c3218 a b) := tc_col a b (p35366 a b) (p15302 a b) (p34894 a b)
theorem p35368 : (c3218 a b) = (c4490 a b) := tc_sym (p35367 a b)
theorem p35369 : (c4490 a b) = (c3218 a b) := tc_sym (p35368 a b)
theorem p35370 : (c4489 a b) = (c5853 a b) := tc_sym (p35187 a b)
theorem p35371 : (c4489 a b) * TCGen.eval a b TCGen.b = (c5854 a b) := tc_cong a b (p35370 a b) (p23420 a b) rfl
theorem p35372 : (c5854 a b) * TCGen.eval a b TCGen.B = (c4489 a b) := tc_inv a b (p35371 a b)
theorem p35373 : (c4469 a b) = (c7447 a b) := tc_sym (p35196 a b)
theorem p35374 : (c4469 a b) * TCGen.eval a b TCGen.A = (c7474 a b) := tc_cong a b (p35373 a b) (p33115 a b) rfl
theorem p35375 : (c7474 a b) * TCGen.eval a b TCGen.a = (c4469 a b) := tc_inv a b (p35374 a b)
theorem p35376 : (c4469 a b) = (c7447 a b) := tc_sym (p35196 a b)
theorem p35377 : (c4469 a b) * TCGen.eval a b TCGen.b = (c4223 a b) := tc_cong a b (p35376 a b) (p32967 a b) rfl
theorem p35378 : (c4223 a b) * TCGen.eval a b TCGen.B = (c4469 a b) := tc_inv a b (p35377 a b)
theorem p35379 : (c4469 a b) = (c7447 a b) := tc_sym (p35196 a b)
theorem p35380 : (c4469 a b) * TCGen.eval a b TCGen.B = (c6195 a b) := tc_cong a b (p35379 a b) (p32961 a b) rfl
theorem p35381 : (c6195 a b) * TCGen.eval a b TCGen.b = (c4469 a b) := tc_inv a b (p35380 a b)
theorem p35382 : (c4496 a b) = (c4607 a b) := tc_sym (p35203 a b)
theorem p35383 : (c4496 a b) * TCGen.eval a b TCGen.a = (c1826 a b) := tc_cong a b (p35382 a b) (p20013 a b) rfl
theorem p35384 : (c1826 a b) * TCGen.eval a b TCGen.A = (c4496 a b) := tc_inv a b (p35383 a b)
theorem p35385 : (c4496 a b) = (c4607 a b) := tc_sym (p35203 a b)
theorem p35386 : (c4497 a b) = (c4436 a b) := tc_col a b (p35385 a b) (p15318 a b) (p34368 a b)
theorem p35387 : (c4436 a b) = (c4497 a b) := tc_sym (p35386 a b)
theorem p35388 : (c4497 a b) = (c4436 a b) := tc_sym (p35387 a b)
theorem p35389 : (c4496 a b) = (c4607 a b) := tc_sym (p35203 a b)
theorem p35390 : (c4496 a b) * TCGen.eval a b TCGen.b = (c2540 a b) := tc_cong a b (p35389 a b) (p23578 a b) rfl
theorem p35391 : (c2540 a b) * TCGen.eval a b TCGen.B = (c4496 a b) := tc_inv a b (p35390 a b)
theorem p35392 : (c4496 a b) = (c4607 a b) := tc_sym (p35203 a b)
theorem p35393 : (c4496 a b) * TCGen.eval a b TCGen.B = (c2664 a b) := tc_cong a b (p35392 a b) (p20019 a b) rfl
theorem p35394 : (c2664 a b) * TCGen.eval a b TCGen.b = (c4496 a b) := tc_inv a b (p35393 a b)
theorem p35395 : (c2364 a b) = (c5376 a b) := tc_sym (p35206 a b)
theorem p35396 : (c2365 a b) = (c5377 a b) := tc_col a b (p35395 a b) (p7594 a b) (p20644 a b)
theorem p35397 : (c5377 a b) = (c2365 a b) := tc_sym (p35396 a b)
theorem p35398 : (c1660 a b) = (c3926 a b) := tc_sym (p35212 a b)
theorem p35399 : (c1661 a b) = (c3925 a b) := tc_col a b (p35398 a b) (p5150 a b) (p12938 a b)
theorem p35400 : (c3925 a b) = (c1661 a b) := tc_sym (p35399 a b)
theorem p35401 : (c1671 a b) = (c3920 a b) := tc_sym (p35215 a b)
theorem p35402 : (c1671 a b) * TCGen.eval a b TCGen.A = (c5895 a b) := tc_cong a b (p35401 a b) (p23526 a b) rfl
theorem p35403 : (c5895 a b) * TCGen.eval a b TCGen.a = (c1671 a b) := tc_inv a b (p35402 a b)
theorem p35404 : (c1671 a b) = (c3920 a b) := tc_sym (p35215 a b)
theorem p35405 : (c1672 a b) = (c3919 a b) := tc_col a b (p35404 a b) (p5184 a b) (p12924 a b)
theorem p35406 : (c3919 a b) = (c1672 a b) := tc_sym (p35405 a b)
theorem p35413 : (c4025 a b) = (c4504 a b) := tc_sym (p35233 a b)
theorem p35414 : (c4024 a b) = (c4505 a b) := tc_col a b (p35413 a b) (p13338 a b) (p15336 a b)
theorem p35415 : (c4505 a b) = (c4024 a b) := tc_sym (p35414 a b)
theorem p35416 : (c3742 a b) = (c3798 a b) := tc_sym (p35240 a b)
theorem p35417 : (c3742 a b) * TCGen.eval a b TCGen.a = (c3797 a b) := tc_cong a b (p35416 a b) (p12524 a b) rfl
theorem p35418 : (c3797 a b) * TCGen.eval a b TCGen.A = (c3742 a b) := tc_inv a b (p35417 a b)
theorem p35419 : (c3742 a b) = (c3798 a b) := tc_sym (p35240 a b)
theorem p35420 : (c3741 a b) = (c3799 a b) := tc_col a b (p35419 a b) (p12377 a b) (p12525 a b)
theorem p35421 : (c3799 a b) = (c3741 a b) := tc_sym (p35420 a b)
theorem p35422 : (c4394 a b) = (c5677 a b) := tc_sym (p35247 a b)
theorem p35423 : (c4394 a b) * TCGen.eval a b TCGen.A = (c296 a b) := tc_cong a b (p35422 a b) (p22501 a b) rfl
theorem p35424 : (c296 a b) * TCGen.eval a b TCGen.a = (c4394 a b) := tc_inv a b (p35423 a b)
theorem p35425 : (c4394 a b) = (c5677 a b) := tc_sym (p35247 a b)
theorem p35426 : (c4440 a b) = (c5678 a b) := tc_col a b (p35425 a b) (p15159 a b) (p22502 a b)
theorem p35427 : (c5678 a b) = (c4440 a b) := tc_sym (p35426 a b)
theorem p35428 : (c4394 a b) = (c5677 a b) := tc_sym (p35247 a b)
theorem p35429 : (c4394 a b) * TCGen.eval a b TCGen.B = (c5680 a b) := tc_cong a b (p35428 a b) (p22508 a b) rfl
theorem p35430 : (c5680 a b) * TCGen.eval a b TCGen.b = (c4394 a b) := tc_inv a b (p35429 a b)
theorem p35431 : (c297 a b) = (c4229 a b) := tc_sym (p35250 a b)
theorem p35432 : (c1207 a b) = (c4228 a b) := tc_col a b (p35431 a b) (p22138 a b) (p14461 a b)
theorem p35433 : (c4228 a b) = (c1207 a b) := tc_sym (p35432 a b)
theorem p35437 : (c4156 a b) = (c7585 a b) := tc_sym (p35253 a b)
theorem p35438 : (c4240 a b) = (c7672 a b) := tc_col a b (p35437 a b) (p14511 a b) (p33722 a b)
theorem p35439 : (c7672 a b) = (c4240 a b) := tc_sym (p35438 a b)
theorem p35443 : (c98 a b) = (c7602 a b) := tc_sym (p35256 a b)
theorem p35444 : (c654 a b) = (c7666 a b) := tc_col a b (p35443 a b) (p1954 a b) (p33712 a b)
theorem p35445 : (c7666 a b) = (c654 a b) := tc_sym (p35444 a b)
theorem p35449 : (c510 a b) = (c7605 a b) := tc_sym (p35259 a b)
theorem p35450 : (c511 a b) = (c7606 a b) := tc_col a b (p35449 a b) (p1433 a b) (p33531 a b)
theorem p35451 : (c7606 a b) = (c511 a b) := tc_sym (p35450 a b)
theorem p35455 : (c1538 a b) = (c4245 a b) := tc_sym (p35263 a b)
theorem p35456 : (c1539 a b) = (c4450 a b) := tc_col a b (p35455 a b) (p4700 a b) (p15202 a b)
theorem p35457 : (c4450 a b) = (c1539 a b) := tc_sym (p35456 a b)
theorem p35458 : (c1538 a b) = (c4245 a b) := tc_sym (p35263 a b)
theorem p35459 : (c1538 a b) * TCGen.eval a b TCGen.A = (c509 a b) := tc_cong a b (p35458 a b) (p14586 a b) rfl
theorem p35460 : (c509 a b) * TCGen.eval a b TCGen.a = (c1538 a b) := tc_inv a b (p35459 a b)
theorem p35461 : (c1538 a b) = (c4245 a b) := tc_sym (p35263 a b)
theorem p35462 : (c7688 a b) = (c4246 a b) := tc_col a b (p35461 a b) (p33760 a b) (p14587 a b)
theorem p35463 : (c4246 a b) = (c7688 a b) := tc_sym (p35462 a b)
theorem p35464 : (c7688 a b) = (c4246 a b) := tc_sym (p35463 a b)
theorem p35465 : (c1538 a b) = (c4245 a b) := tc_sym (p35263 a b)
theorem p35466 : (c1537 a b) = (c4248 a b) := tc_col a b (p35465 a b) (p4699 a b) (p14593 a b)
theorem p35467 : (c4248 a b) = (c1537 a b) := tc_sym (p35466 a b)
theorem p35468 : (c508 a b) = (c7517 a b) := tc_sym (p35266 a b)
theorem p35469 : (c4336 a b) = (c1539 a b) := tc_col a b (p35468 a b) (p14838 a b) (p33226 a b)
theorem p35470 : (c1539 a b) = (c4336 a b) := tc_sym (p35469 a b)
theorem p35471 : (c4336 a b) = (c1539 a b) := tc_sym (p35470 a b)
theorem p35472 : (c508 a b) = (c7517 a b) := tc_sym (p35266 a b)
theorem p35473 : (c507 a b) = (c7658 a b) := tc_col a b (p35472 a b) (p1428 a b) (p33681 a b)
theorem p35474 : (c7658 a b) = (c507 a b) := tc_sym (p35473 a b)
theorem p35475 : (c4395 a b) = (c4457 a b) := tc_sym (p35274 a b)
theorem p35476 : (c4395 a b) * TCGen.eval a b TCGen.a = (c295 a b) := tc_cong a b (p35475 a b) (p35268 a b) rfl
theorem p35477 : (c295 a b) * TCGen.eval a b TCGen.A = (c4395 a b) := tc_inv a b (p35476 a b)
theorem p35478 : (c4395 a b) = (c4457 a b) := tc_sym (p35274 a b)
theorem p35479 : (c4396 a b) = (c2869 a b) := tc_col a b (p35478 a b) (p15034 a b) (p35278 a b)
theorem p35480 : (c2869 a b) = (c4396 a b) := tc_sym (p35479 a b)
theorem p35481 : (c4396 a b) = (c2869 a b) := tc_sym (p35480 a b)
theorem p35482 : (c4395 a b) = (c4457 a b) := tc_sym (p35274 a b)
theorem p35483 : (c4395 a b) * TCGen.eval a b TCGen.B = (c7631 a b) := tc_cong a b (p35482 a b) (p35282 a b) rfl
theorem p35484 : (c7631 a b) * TCGen.eval a b TCGen.b = (c4395 a b) := tc_inv a b (p35483 a b)
theorem p35485 : (c4461 a b) = (c5961 a b) := tc_sym (p35286 a b)
theorem p35486 : (c4462 a b) = (c5962 a b) := tc_col a b (p35485 a b) (p15230 a b) (p23916 a b)
theorem p35487 : (c5962 a b) = (c4462 a b) := tc_sym (p35486 a b)
theorem p35488 : (c4461 a b) = (c5961 a b) := tc_sym (p35286 a b)
theorem p35489 : (c4461 a b) * TCGen.eval a b TCGen.b = (c5960 a b) := tc_cong a b (p35488 a b) (p23915 a b) rfl
theorem p35490 : (c5960 a b) * TCGen.eval a b TCGen.B = (c4461 a b) := tc_inv a b (p35489 a b)
theorem p35491 : (c4461 a b) = (c5961 a b) := tc_sym (p35286 a b)
theorem p35492 : (c4461 a b) * TCGen.eval a b TCGen.B = (c7593 a b) := tc_cong a b (p35491 a b) (p33843 a b) rfl
theorem p35493 : (c7593 a b) * TCGen.eval a b TCGen.b = (c4461 a b) := tc_inv a b (p35492 a b)
theorem p35494 : (c3164 a b) = (c7525 a b) := tc_sym (p35301 a b)
theorem p35495 : (c4378 a b) = (c7524 a b) := tc_col a b (p35494 a b) (p15047 a b) (p33265 a b)
theorem p35496 : (c7524 a b) = (c4378 a b) := tc_sym (p35495 a b)
theorem p35497 : (c3164 a b) = (c7525 a b) := tc_sym (p35301 a b)
theorem p35498 : (c3164 a b) * TCGen.eval a b TCGen.b = (c7712 a b) := tc_cong a b (p35497 a b) (p34122 a b) rfl
theorem p35499 : (c7712 a b) * TCGen.eval a b TCGen.B = (c3164 a b) := tc_inv a b (p35498 a b)
theorem p35500 : (c3164 a b) = (c7525 a b) := tc_sym (p35301 a b)
theorem p35501 : (c3163 a b) = (c7641 a b) := tc_col a b (p35500 a b) (p10314 a b) (p33622 a b)
theorem p35502 : (c7641 a b) = (c3163 a b) := tc_sym (p35501 a b)
theorem p35503 : (c4381 a b) = (c7697 a b) := tc_sym (p35304 a b)
theorem p35504 : (c4381 a b) * TCGen.eval a b TCGen.b = (c5687 a b) := tc_cong a b (p35503 a b) (p33889 a b) rfl
theorem p35505 : (c5687 a b) * TCGen.eval a b TCGen.B = (c4381 a b) := tc_inv a b (p35504 a b)
theorem p35506 : (c3166 a b) = (c7561 a b) := tc_sym (p35307 a b)
theorem p35507 : (c3167 a b) = (c7560 a b) := tc_col a b (p35506 a b) (p10319 a b) (p33365 a b)
theorem p35508 : (c7560 a b) = (c3167 a b) := tc_sym (p35507 a b)
theorem p35509 : (c3166 a b) = (c7561 a b) := tc_sym (p35307 a b)
theorem p35510 : (c4345 a b) = (c5687 a b) := tc_col a b (p35509 a b) (p14859 a b) (p33880 a b)
theorem p35511 : (c5687 a b) = (c4345 a b) := tc_sym (p35510 a b)
theorem p35512 : (c4461 a b) = (c4473 a b) := tc_sym (p35310 a b)
theorem p35513 : (c4462 a b) = (c4474 a b) := tc_col a b (p35512 a b) (p15230 a b) (p15266 a b)
theorem p35514 : (c4474 a b) = (c4462 a b) := tc_sym (p35513 a b)
theorem p35518 : (c4257 a b) = (c4376 a b) := tc_sym (p35314 a b)
theorem p35519 : (c4257 a b) * TCGen.eval a b TCGen.B = (c4377 a b) := tc_cong a b (p35518 a b) (p14931 a b) rfl
theorem p35520 : (c4377 a b) * TCGen.eval a b TCGen.b = (c4257 a b) := tc_inv a b (p35519 a b)
theorem p35530 : (c4389 a b) = (c7659 a b) := tc_sym (p35326 a b)
theorem p35531 : (c1149 a b) = (c7660 a b) := tc_col a b (p35530 a b) (p20570 a b) (p33684 a b)
theorem p35532 : (c7660 a b) = (c1149 a b) := tc_sym (p35531 a b)
theorem p35536 : (c3469 a b) = (c4305 a b) := tc_sym (p35333 a b)
theorem p35537 : (c3469 a b) * TCGen.eval a b TCGen.A = (c1073 a b) := tc_cong a b (p35536 a b) (p14738 a b) rfl
theorem p35538 : (c1073 a b) * TCGen.eval a b TCGen.a = (c3469 a b) := tc_inv a b (p35537 a b)
theorem p35539 : (c3469 a b) = (c4305 a b) := tc_sym (p35333 a b)
theorem p35540 : (c3469 a b) * TCGen.eval a b TCGen.b = (c4544 a b) := tc_cong a b (p35539 a b) (p25308 a b) rfl
theorem p35541 : (c4544 a b) * TCGen.eval a b TCGen.B = (c3469 a b) := tc_inv a b (p35540 a b)
theorem p35542 : (c3469 a b) = (c4305 a b) := tc_sym (p35333 a b)
theorem p35543 : (c3468 a b) = (c4442 a b) := tc_col a b (p35542 a b) (p11190 a b) (p25311 a b)
theorem p35544 : (c4442 a b) = (c3468 a b) := tc_sym (p35543 a b)
theorem p35548 : (c4510 a b) = (c7582 a b) := tc_sym (p35343 a b)
theorem p35549 : (c4510 a b) * TCGen.eval a b TCGen.B = (c3470 a b) := tc_cong a b (p35548 a b) (p33418 a b) rfl
theorem p35550 : (c3470 a b) * TCGen.eval a b TCGen.b = (c4510 a b) := tc_inv a b (p35549 a b)
theorem p35551 : (c4389 a b) = (c7669 a b) := tc_sym (p35346 a b)
theorem p35552 : (c1149 a b) = (c7670 a b) := tc_col a b (p35551 a b) (p20570 a b) (p33716 a b)
theorem p35553 : (c7670 a b) = (c1149 a b) := tc_sym (p35552 a b)
theorem p35554 : (c1540 a b) = (c4335 a b) := tc_sym (p35349 a b)
theorem p35555 : (c1540 a b) * TCGen.eval a b TCGen.B = (c4334 a b) := tc_cong a b (p35554 a b) (p14834 a b) rfl
theorem p35556 : (c4334 a b) * TCGen.eval a b TCGen.b = (c1540 a b) := tc_inv a b (p35555 a b)
theorem p35557 : (c4358 a b) = (c5136 a b) := tc_sym (p35353 a b)
theorem p35558 : (c4358 a b) * TCGen.eval a b TCGen.a = (c5137 a b) := tc_cong a b (p35557 a b) (p17967 a b) rfl
theorem p35559 : (c5137 a b) * TCGen.eval a b TCGen.A = (c4358 a b) := tc_inv a b (p35558 a b)
theorem p35560 : (c4358 a b) = (c5136 a b) := tc_sym (p35353 a b)
theorem p35561 : (c4358 a b) * TCGen.eval a b TCGen.b = (c3472 a b) := tc_cong a b (p35560 a b) (p29133 a b) rfl
theorem p35562 : (c3472 a b) * TCGen.eval a b TCGen.B = (c4358 a b) := tc_inv a b (p35561 a b)
theorem p35563 : (c4358 a b) = (c5136 a b) := tc_sym (p35353 a b)
theorem p35564 : (c4358 a b) * TCGen.eval a b TCGen.B = (c5135 a b) := tc_cong a b (p35563 a b) (p17966 a b) rfl
theorem p35565 : (c5135 a b) * TCGen.eval a b TCGen.b = (c4358 a b) := tc_inv a b (p35564 a b)
theorem p35566 : (c3218 a b) = (c4490 a b) := tc_sym (p35369 a b)
theorem p35567 : (c3218 a b) * TCGen.eval a b TCGen.a = (c4489 a b) := tc_cong a b (p35566 a b) (p15303 a b) rfl
theorem p35568 : (c4489 a b) * TCGen.eval a b TCGen.A = (c3218 a b) := tc_inv a b (p35567 a b)
theorem p35569 : (c3218 a b) = (c4490 a b) := tc_sym (p35369 a b)
theorem p35570 : (c6069 a b) = (c4491 a b) := tc_col a b (p35569 a b) (p34896 a b) (p15304 a b)
theorem p35571 : (c4491 a b) = (c6069 a b) := tc_sym (p35570 a b)
theorem p35572 : (c6069 a b) = (c4491 a b) := tc_sym (p35571 a b)
theorem p35573 : (c4436 a b) = (c4497 a b) := tc_sym (p35388 a b)
theorem p35574 : (c4436 a b) * TCGen.eval a b TCGen.a = (c4496 a b) := tc_cong a b (p35573 a b) (p15319 a b) rfl
theorem p35575 : (c4496 a b) * TCGen.eval a b TCGen.A = (c4436 a b) := tc_inv a b (p35574 a b)
theorem p35576 : (c4436 a b) = (c4497 a b) := tc_sym (p35388 a b)
theorem p35577 : (c4435 a b) = (c4498 a b) := tc_col a b (p35576 a b) (p15137 a b) (p15320 a b)
theorem p35578 : (c4498 a b) = (c4435 a b) := tc_sym (p35577 a b)
theorem p35579 : (c2365 a b) = (c5377 a b) := tc_sym (p35397 a b)
theorem p35580 : (c2365 a b) * TCGen.eval a b TCGen.a = (c1823 a b) := tc_cong a b (p35579 a b) (p31476 a b) rfl
theorem p35581 : (c1823 a b) * TCGen.eval a b TCGen.A = (c2365 a b) := tc_inv a b (p35580 a b)
theorem p35582 : (c2365 a b) = (c5377 a b) := tc_sym (p35397 a b)
theorem p35583 : (c2366 a b) = (c1825 a b) := tc_col a b (p35582 a b) (p7596 a b) (p20646 a b)
theorem p35584 : (c1825 a b) = (c2366 a b) := tc_sym (p35583 a b)
theorem p35585 : (c2366 a b) = (c1825 a b) := tc_sym (p35584 a b)
theorem p35586 : (c1661 a b) = (c3925 a b) := tc_sym (p35400 a b)
theorem p35587 : (c1661 a b) * TCGen.eval a b TCGen.A = (c3924 a b) := tc_cong a b (p35586 a b) (p12936 a b) rfl
theorem p35588 : (c3924 a b) * TCGen.eval a b TCGen.a = (c1661 a b) := tc_inv a b (p35587 a b)
theorem p35589 : (c1672 a b) = (c3919 a b) := tc_sym (p35406 a b)
theorem p35590 : (c1672 a b) * TCGen.eval a b TCGen.A = (c3918 a b) := tc_cong a b (p35589 a b) (p12922 a b) rfl
theorem p35591 : (c3918 a b) * TCGen.eval a b TCGen.a = (c1672 a b) := tc_inv a b (p35590 a b)
theorem p35595 : (c4024 a b) = (c4505 a b) := tc_sym (p35415 a b)
theorem p35596 : (c4024 a b) * TCGen.eval a b TCGen.b = (c4430 a b) := tc_cong a b (p35595 a b) (p15338 a b) rfl
theorem p35597 : (c4430 a b) * TCGen.eval a b TCGen.B = (c4024 a b) := tc_inv a b (p35596 a b)
theorem p35598 : (c3741 a b) = (c3799 a b) := tc_sym (p35421 a b)
theorem p35599 : (c4127 a b) = (c3800 a b) := tc_col a b (p35598 a b) (p32481 a b) (p12527 a b)
theorem p35600 : (c3800 a b) = (c4127 a b) := tc_sym (p35599 a b)
theorem p35601 : (c4127 a b) = (c3800 a b) := tc_sym (p35600 a b)
theorem p35602 : (c4440 a b) = (c5678 a b) := tc_sym (p35427 a b)
theorem p35603 : (c4441 a b) = (c3467 a b) := tc_col a b (p35602 a b) (p15161 a b) (p28396 a b)
theorem p35604 : (c3467 a b) = (c4441 a b) := tc_sym (p35603 a b)
theorem p35605 : (c4441 a b) = (c3467 a b) := tc_sym (p35604 a b)
theorem p35606 : (c4440 a b) = (c5678 a b) := tc_sym (p35427 a b)
theorem p35607 : (c4440 a b) * TCGen.eval a b TCGen.A = (c7105 a b) := tc_cong a b (p35606 a b) (p28394 a b) rfl
theorem p35608 : (c7105 a b) * TCGen.eval a b TCGen.a = (c4440 a b) := tc_inv a b (p35607 a b)
theorem p35609 : (c4440 a b) = (c5678 a b) := tc_sym (p35427 a b)
theorem p35610 : (c4440 a b) * TCGen.eval a b TCGen.b = (c5679 a b) := tc_cong a b (p35609 a b) (p22504 a b) rfl
theorem p35611 : (c5679 a b) * TCGen.eval a b TCGen.B = (c4440 a b) := tc_inv a b (p35610 a b)
theorem p35612 : (c1207 a b) = (c4228 a b) := tc_sym (p35433 a b)
theorem p35613 : (c1543 a b) = (c4227 a b) := tc_col a b (p35612 a b) (p4710 a b) (p14459 a b)
theorem p35614 : (c4227 a b) = (c1543 a b) := tc_sym (p35613 a b)
theorem p35621 : (c4240 a b) = (c7672 a b) := tc_sym (p35439 a b)
theorem p35622 : (c4241 a b) = (c7673 a b) := tc_col a b (p35621 a b) (p14513 a b) (p33724 a b)
theorem p35623 : (c7673 a b) = (c4241 a b) := tc_sym (p35622 a b)
theorem p35624 : (c654 a b) = (c7666 a b) := tc_sym (p35445 a b)
theorem p35625 : (c4136 a b) = (c7681 a b) := tc_col a b (p35624 a b) (p14178 a b) (p33742 a b)
theorem p35626 : (c7681 a b) = (c4136 a b) := tc_sym (p35625 a b)
theorem p35630 : (c511 a b) = (c7606 a b) := tc_sym (p35451 a b)
theorem p35631 : (c3897 a b) = (c7607 a b) := tc_col a b (p35630 a b) (p19700 a b) (p33533 a b)
theorem p35632 : (c7607 a b) = (c3897 a b) := tc_sym (p35631 a b)
theorem p35633 : (c511 a b) = (c7606 a b) := tc_sym (p35451 a b)
theorem p35634 : (c512 a b) = (c7645 a b) := tc_col a b (p35633 a b) (p1435 a b) (p33646 a b)
theorem p35635 : (c7645 a b) = (c512 a b) := tc_sym (p35634 a b)
theorem p35639 : (c1539 a b) = (c4450 a b) := tc_sym (p35457 a b)
theorem p35640 : (c1539 a b) * TCGen.eval a b TCGen.a = (c4451 a b) := tc_cong a b (p35639 a b) (p15204 a b) rfl
theorem p35641 : (c4451 a b) * TCGen.eval a b TCGen.A = (c1539 a b) := tc_inv a b (p35640 a b)
theorem p35642 : (c4246 a b) = (c7688 a b) := tc_sym (p35464 a b)
theorem p35643 : (c4247 a b) = (c7689 a b) := tc_col a b (p35642 a b) (p14589 a b) (p33762 a b)
theorem p35644 : (c7689 a b) = (c4247 a b) := tc_sym (p35643 a b)
theorem p35645 : (c4246 a b) = (c7688 a b) := tc_sym (p35464 a b)
theorem p35646 : (c4246 a b) * TCGen.eval a b TCGen.B = (c1538 a b) := tc_cong a b (p35645 a b) (p33761 a b) rfl
theorem p35647 : (c1538 a b) * TCGen.eval a b TCGen.b = (c4246 a b) := tc_inv a b (p35646 a b)
theorem p35648 : (c1537 a b) = (c4248 a b) := tc_sym (p35467 a b)
theorem p35649 : (c1536 a b) = (c4429 a b) := tc_col a b (p35648 a b) (p4697 a b) (p15123 a b)
theorem p35650 : (c4429 a b) = (c1536 a b) := tc_sym (p35649 a b)
theorem p35651 : (c1537 a b) = (c4248 a b) := tc_sym (p35467 a b)
theorem p35652 : (c7698 a b) = (c4247 a b) := tc_col a b (p35651 a b) (p33784 a b) (p31395 a b)
theorem p35653 : (c4247 a b) = (c7698 a b) := tc_sym (p35652 a b)
theorem p35654 : (c7698 a b) = (c4247 a b) := tc_sym (p35653 a b)
theorem p35655 : (c1539 a b) = (c4336 a b) := tc_sym (p35471 a b)
theorem p35656 : (c4451 a b) = (c508 a b) := tc_col a b (p35655 a b) (p35640 a b) (p14837 a b)
theorem p35657 : (c508 a b) = (c4451 a b) := tc_sym (p35656 a b)
theorem p35658 : (c4451 a b) = (c508 a b) := tc_sym (p35657 a b)
theorem p35662 : (c1539 a b) = (c4336 a b) := tc_sym (p35471 a b)
theorem p35663 : (c1539 a b) * TCGen.eval a b TCGen.b = (c4344 a b) := tc_cong a b (p35662 a b) (p14858 a b) rfl
theorem p35664 : (c4344 a b) * TCGen.eval a b TCGen.B = (c1539 a b) := tc_inv a b (p35663 a b)
theorem p35665 : (c507 a b) = (c7658 a b) := tc_sym (p35474 a b)
theorem p35666 : (c4439 a b) = (c7718 a b) := tc_col a b (p35665 a b) (p15156 a b) (p34138 a b)
theorem p35667 : (c7718 a b) = (c4439 a b) := tc_sym (p35666 a b)
theorem p35671 : (c2869 a b) = (c4396 a b) := tc_sym (p35481 a b)
theorem p35672 : (c2869 a b) * TCGen.eval a b TCGen.B = (c4395 a b) := tc_cong a b (p35671 a b) (p15035 a b) rfl
theorem p35673 : (c4395 a b) * TCGen.eval a b TCGen.b = (c2869 a b) := tc_inv a b (p35672 a b)
theorem p35674 : (c4462 a b) = (c5962 a b) := tc_sym (p35487 a b)
theorem p35675 : (c4462 a b) * TCGen.eval a b TCGen.a = (c1343 a b) := tc_cong a b (p35674 a b) (p31448 a b) rfl
theorem p35676 : (c1343 a b) * TCGen.eval a b TCGen.A = (c4462 a b) := tc_inv a b (p35675 a b)
theorem p35677 : (c4462 a b) = (c5962 a b) := tc_sym (p35487 a b)
theorem p35678 : (c4463 a b) = (c5238 a b) := tc_col a b (p35677 a b) (p15232 a b) (p29364 a b)
theorem p35679 : (c5238 a b) = (c4463 a b) := tc_sym (p35678 a b)
theorem p35680 : (c4462 a b) = (c5962 a b) := tc_sym (p35487 a b)
theorem p35681 : (c4462 a b) * TCGen.eval a b TCGen.B = (c6540 a b) := tc_cong a b (p35680 a b) (p34031 a b) rfl
theorem p35682 : (c6540 a b) * TCGen.eval a b TCGen.b = (c4462 a b) := tc_inv a b (p35681 a b)
theorem p35683 : (c4378 a b) = (c7524 a b) := tc_sym (p35496 a b)
theorem p35684 : (c4468 a b) = (c7523 a b) := tc_col a b (p35683 a b) (p15244 a b) (p33263 a b)
theorem p35685 : (c7523 a b) = (c4468 a b) := tc_sym (p35684 a b)
theorem p35689 : (c3163 a b) = (c7641 a b) := tc_sym (p35502 a b)
theorem p35690 : (c3163 a b) * TCGen.eval a b TCGen.B = (c7708 a b) := tc_cong a b (p35689 a b) (p33917 a b) rfl
theorem p35691 : (c7708 a b) * TCGen.eval a b TCGen.b = (c3163 a b) := tc_inv a b (p35690 a b)
theorem p35692 : (c3167 a b) = (c7560 a b) := tc_sym (p35508 a b)
theorem p35693 : (c7135 a b) = (c7559 a b) := tc_col a b (p35692 a b) (p29685 a b) (p33363 a b)
theorem p35694 : (c7559 a b) = (c7135 a b) := tc_sym (p35693 a b)
theorem p35695 : (c4345 a b) = (c5687 a b) := tc_sym (p35511 a b)
theorem p35696 : (c4346 a b) = (c5688 a b) := tc_col a b (p35695 a b) (p14861 a b) (p22588 a b)
theorem p35697 : (c5688 a b) = (c4346 a b) := tc_sym (p35696 a b)
theorem p35698 : (c4345 a b) = (c5687 a b) := tc_sym (p35511 a b)
theorem p35699 : (c4345 a b) * TCGen.eval a b TCGen.A = (c4734 a b) := tc_cong a b (p35698 a b) (p22687 a b) rfl
theorem p35700 : (c4734 a b) * TCGen.eval a b TCGen.a = (c4345 a b) := tc_inv a b (p35699 a b)
theorem p35701 : (c4345 a b) = (c5687 a b) := tc_sym (p35511 a b)
theorem p35702 : (c4374 a b) = (c4381 a b) := tc_col a b (p35701 a b) (p14925 a b) (p35505 a b)
theorem p35703 : (c4381 a b) = (c4374 a b) := tc_sym (p35702 a b)
theorem p35704 : (c4462 a b) = (c4474 a b) := tc_sym (p35514 a b)
theorem p35705 : (c6540 a b) = (c4475 a b) := tc_col a b (p35704 a b) (p35681 a b) (p15268 a b)
theorem p35706 : (c4475 a b) = (c6540 a b) := tc_sym (p35705 a b)
theorem p35707 : (c6540 a b) = (c4475 a b) := tc_sym (p35706 a b)
theorem p35708 : (c3165 a b) * TCGen.eval a b TCGen.b = (c4374 a b) := tc_cong a b rfl (p14944 a b) (p35703 a b)
theorem p35709 : (c4374 a b) * TCGen.eval a b TCGen.B = (c3165 a b) := tc_inv a b (p35708 a b)
theorem p35713 : (c1149 a b) = (c7660 a b) := tc_sym (p35532 a b)
theorem p35714 : (c1148 a b) = (c7661 a b) := tc_col a b (p35713 a b) (p3389 a b) (p33686 a b)
theorem p35715 : (c7661 a b) = (c1148 a b) := tc_sym (p35714 a b)
theorem p35716 : (c3468 a b) = (c4442 a b) := tc_sym (p35544 a b)
theorem p35717 : (c7118 a b) = (c4533 a b) := tc_col a b (p35716 a b) (p28453 a b) (p15454 a b)
theorem p35718 : (c4533 a b) = (c7118 a b) := tc_sym (p35717 a b)
theorem p35719 : (c7118 a b) = (c4533 a b) := tc_sym (p35718 a b)
theorem p35720 : (c1149 a b) = (c7670 a b) := tc_sym (p35553 a b)
theorem p35721 : (c4467 a b) = (c7671 a b) := tc_col a b (p35720 a b) (p15243 a b) (p33718 a b)
theorem p35722 : (c7671 a b) = (c4467 a b) := tc_sym (p35721 a b)
theorem p35723 : (c4491 a b) = (c6069 a b) := tc_sym (p35572 a b)
theorem p35724 : (c4492 a b) = (c6068 a b) := tc_col a b (p35723 a b) (p15306 a b) (p24275 a b)
theorem p35725 : (c6068 a b) = (c4492 a b) := tc_sym (p35724 a b)
theorem p35726 : (c4491 a b) = (c6069 a b) := tc_sym (p35572 a b)
theorem p35727 : (c4491 a b) * TCGen.eval a b TCGen.B = (c3218 a b) := tc_cong a b (p35726 a b) (p34897 a b) rfl
theorem p35728 : (c3218 a b) * TCGen.eval a b TCGen.b = (c4491 a b) := tc_inv a b (p35727 a b)
theorem p35729 : (c4435 a b) = (c4498 a b) := tc_sym (p35578 a b)
theorem p35730 : (c7453 a b) = (c4499 a b) := tc_col a b (p35729 a b) (p34361 a b) (p15322 a b)
theorem p35731 : (c4499 a b) = (c7453 a b) := tc_sym (p35730 a b)
theorem p35732 : (c7453 a b) = (c4499 a b) := tc_sym (p35731 a b)
theorem p35733 : (c4435 a b) = (c4498 a b) := tc_sym (p35578 a b)
theorem p35734 : (c4435 a b) * TCGen.eval a b TCGen.B = (c6104 a b) := tc_cong a b (p35733 a b) (p34709 a b) rfl
theorem p35735 : (c6104 a b) * TCGen.eval a b TCGen.b = (c4435 a b) := tc_inv a b (p35734 a b)
theorem p35736 : (c1825 a b) = (c2366 a b) := tc_sym (p35585 a b)
theorem p35737 : (c1825 a b) * TCGen.eval a b TCGen.a = (c2365 a b) := tc_cong a b (p35736 a b) (p7597 a b) rfl
theorem p35738 : (c2365 a b) * TCGen.eval a b TCGen.A = (c1825 a b) := tc_inv a b (p35737 a b)
theorem p35739 : (c1825 a b) = (c2366 a b) := tc_sym (p35585 a b)
theorem p35740 : (c1824 a b) = (c5528 a b) := tc_col a b (p35739 a b) (p5638 a b) (p29118 a b)
theorem p35741 : (c5528 a b) = (c1824 a b) := tc_sym (p35740 a b)
theorem p35742 : (c1825 a b) = (c2366 a b) := tc_sym (p35585 a b)
theorem p35743 : (c1825 a b) * TCGen.eval a b TCGen.b = (c2367 a b) := tc_cong a b (p35742 a b) (p7598 a b) rfl
theorem p35744 : (c2367 a b) * TCGen.eval a b TCGen.B = (c1825 a b) := tc_inv a b (p35743 a b)
theorem p35748 : (c3800 a b) = (c4127 a b) := tc_sym (p35601 a b)
theorem p35749 : (c3800 a b) * TCGen.eval a b TCGen.a = (c4126 a b) := tc_cong a b (p35748 a b) (p14054 a b) rfl
theorem p35750 : (c4126 a b) * TCGen.eval a b TCGen.A = (c3800 a b) := tc_inv a b (p35749 a b)
theorem p35751 : (c3800 a b) = (c4127 a b) := tc_sym (p35601 a b)
theorem p35752 : (c3800 a b) * TCGen.eval a b TCGen.A = (c3741 a b) := tc_cong a b (p35751 a b) (p32482 a b) rfl
theorem p35754 : (c3800 a b) = (c4127 a b) := tc_sym (p35601 a b)
theorem p35755 : (c3800 a b) * TCGen.eval a b TCGen.B = (c2545 a b) := tc_cong a b (p35754 a b) (p32403 a b) rfl
theorem p35756 : (c2545 a b) * TCGen.eval a b TCGen.b = (c3800 a b) := tc_inv a b (p35755 a b)
theorem p35757 : (c3467 a b) = (c4441 a b) := tc_sym (p35605 a b)
theorem p35758 : (c3467 a b) * TCGen.eval a b TCGen.A = (c4440 a b) := tc_cong a b (p35757 a b) (p15162 a b) rfl
theorem p35759 : (c4440 a b) * TCGen.eval a b TCGen.a = (c3467 a b) := tc_inv a b (p35758 a b)
theorem p35760 : (c1543 a b) = (c4227 a b) := tc_sym (p35614 a b)
theorem p35761 : (c4433 a b) = (c4226 a b) := tc_col a b (p35760 a b) (p34344 a b) (p14457 a b)
theorem p35762 : (c4226 a b) = (c4433 a b) := tc_sym (p35761 a b)
theorem p35763 : (c4433 a b) = (c4226 a b) := tc_sym (p35762 a b)
theorem p35764 : (c4241 a b) = (c7673 a b) := tc_sym (p35623 a b)
theorem p35765 : (c4369 a b) = (c7674 a b) := tc_col a b (p35764 a b) (p14913 a b) (p33726 a b)
theorem p35766 : (c7674 a b) = (c4369 a b) := tc_sym (p35765 a b)
theorem p35767 : (c4136 a b) = (c7681 a b) := tc_sym (p35626 a b)
theorem p35768 : (c4137 a b) = (c7682 a b) := tc_col a b (p35767 a b) (p14180 a b) (p33744 a b)
theorem p35769 : (c7682 a b) = (c4137 a b) := tc_sym (p35768 a b)
theorem p35773 : (c3897 a b) = (c7607 a b) := tc_sym (p35632 a b)
theorem p35774 : (c3896 a b) = (c7608 a b) := tc_col a b (p35773 a b) (p12866 a b) (p33535 a b)
theorem p35775 : (c7608 a b) = (c3896 a b) := tc_sym (p35774 a b)
theorem p35776 : (c3897 a b) = (c7607 a b) := tc_sym (p35632 a b)
theorem p35777 : (c4411 a b) = (c7619 a b) := tc_col a b (p35776 a b) (p19702 a b) (p33644 a b)
theorem p35778 : (c7619 a b) = (c4411 a b) := tc_sym (p35777 a b)
theorem p35779 : (c512 a b) = (c7645 a b) := tc_sym (p35635 a b)
theorem p35780 : (c673 a b) = (c6285 a b) := tc_col a b (p35779 a b) (p2020 a b) (p34185 a b)
theorem p35781 : (c6285 a b) = (c673 a b) := tc_sym (p35780 a b)
theorem p35782 : (c4247 a b) = (c7689 a b) := tc_sym (p35644 a b)
theorem p35783 : (c4247 a b) * TCGen.eval a b TCGen.b = (c7690 a b) := tc_cong a b (p35782 a b) (p33764 a b) rfl
theorem p35784 : (c7690 a b) * TCGen.eval a b TCGen.B = (c4247 a b) := tc_inv a b (p35783 a b)
theorem p35785 : (c1536 a b) = (c4429 a b) := tc_sym (p35650 a b)
theorem p35786 : (c1549 a b) = (c4428 a b) := tc_col a b (p35785 a b) (p4726 a b) (p15121 a b)
theorem p35787 : (c4428 a b) = (c1549 a b) := tc_sym (p35786 a b)
theorem p35788 : (c4247 a b) = (c7698 a b) := tc_sym (p35654 a b)
theorem p35789 : (c7690 a b) = (c1537 a b) := tc_col a b (p35788 a b) (p35783 a b) (p33785 a b)
theorem p35790 : (c1537 a b) = (c7690 a b) := tc_sym (p35789 a b)
theorem p35791 : (c7690 a b) = (c1537 a b) := tc_sym (p35790 a b)
theorem p35792 : (c508 a b) = (c4451 a b) := tc_sym (p35658 a b)
theorem p35793 : (c508 a b) * TCGen.eval a b TCGen.A = (c1539 a b) := tc_cong a b (p35792 a b) (p35641 a b) rfl
theorem p35794 : (c1539 a b) * TCGen.eval a b TCGen.a = (c508 a b) := tc_inv a b (p35793 a b)
theorem p35795 : (c508 a b) = (c4451 a b) := tc_sym (p35658 a b)
theorem p35796 : (c507 a b) = (c4452 a b) := tc_col a b (p35795 a b) (p1428 a b) (p15206 a b)
theorem p35797 : (c4452 a b) = (c507 a b) := tc_sym (p35796 a b)
theorem p35801 : (c4439 a b) = (c7718 a b) := tc_sym (p35667 a b)
theorem p35802 : (c4439 a b) * TCGen.eval a b TCGen.B = (c7717 a b) := tc_cong a b (p35801 a b) (p34136 a b) rfl
theorem p35803 : (c7717 a b) * TCGen.eval a b TCGen.b = (c4439 a b) := tc_inv a b (p35802 a b)
theorem p35807 : (c4463 a b) = (c5238 a b) := tc_sym (p35679 a b)
theorem p35808 : (c4463 a b) * TCGen.eval a b TCGen.a = (c3628 a b) := tc_cong a b (p35807 a b) (p28540 a b) rfl
theorem p35809 : (c3628 a b) * TCGen.eval a b TCGen.A = (c4463 a b) := tc_inv a b (p35808 a b)
theorem p35810 : (c4463 a b) = (c5238 a b) := tc_sym (p35679 a b)
theorem p35811 : (c4463 a b) * TCGen.eval a b TCGen.A = (c6537 a b) := tc_cong a b (p35810 a b) (p33998 a b) rfl
theorem p35812 : (c6537 a b) * TCGen.eval a b TCGen.a = (c4463 a b) := tc_inv a b (p35811 a b)
theorem p35813 : (c4463 a b) = (c5238 a b) := tc_sym (p35679 a b)
theorem p35814 : (c4464 a b) = (c5239 a b) := tc_col a b (p35813 a b) (p15234 a b) (p19387 a b)
theorem p35815 : (c5239 a b) = (c4464 a b) := tc_sym (p35814 a b)
theorem p35816 : (c4468 a b) = (c7523 a b) := tc_sym (p35685 a b)
theorem p35817 : (c4469 a b) = (c7522 a b) := tc_col a b (p35816 a b) (p15246 a b) (p33261 a b)
theorem p35818 : (c7522 a b) = (c4469 a b) := tc_sym (p35817 a b)
theorem p35819 : (c7135 a b) = (c7559 a b) := tc_sym (p35694 a b)
theorem p35820 : (c7134 a b) = (c7558 a b) := tc_col a b (p35819 a b) (p29683 a b) (p33361 a b)
theorem p35821 : (c7558 a b) = (c7134 a b) := tc_sym (p35820 a b)
theorem p35822 : (c4346 a b) = (c5688 a b) := tc_sym (p35697 a b)
theorem p35823 : (c4347 a b) = (c5689 a b) := tc_col a b (p35822 a b) (p14863 a b) (p22590 a b)
theorem p35824 : (c5689 a b) = (c4347 a b) := tc_sym (p35823 a b)
theorem p35825 : (c4346 a b) = (c5688 a b) := tc_sym (p35697 a b)
theorem p35826 : (c4346 a b) * TCGen.eval a b TCGen.B = (c5693 a b) := tc_cong a b (p35825 a b) (p22748 a b) rfl
theorem p35827 : (c5693 a b) * TCGen.eval a b TCGen.b = (c4346 a b) := tc_inv a b (p35826 a b)
theorem p35828 : (c3165 a b) * TCGen.eval a b TCGen.b = (c4374 a b) := tc_inv a b (p35709 a b)
theorem p35829 : (c4475 a b) = (c6540 a b) := tc_sym (p35707 a b)
theorem p35830 : (c4475 a b) * TCGen.eval a b TCGen.a = (c5452 a b) := tc_cong a b (p35829 a b) (p34066 a b) rfl
theorem p35831 : (c5452 a b) * TCGen.eval a b TCGen.A = (c4475 a b) := tc_inv a b (p35830 a b)
theorem p35832 : (c4475 a b) = (c6540 a b) := tc_sym (p35707 a b)
theorem p35833 : (c4475 a b) * TCGen.eval a b TCGen.b = (c4462 a b) := tc_cong a b (p35832 a b) (p35682 a b) rfl
theorem p35834 : (c4462 a b) * TCGen.eval a b TCGen.B = (c4475 a b) := tc_inv a b (p35833 a b)
theorem p35835 : (c4475 a b) = (c6540 a b) := tc_sym (p35707 a b)
theorem p35836 : (c4476 a b) = (c5239 a b) := tc_col a b (p35835 a b) (p15270 a b) (p34033 a b)
theorem p35837 : (c4476 a b) = (c4464 a b) := tc_trans (p35836 a b) (p35815 a b)
theorem p35838 : (c4464 a b) = (c4476 a b) := tc_sym (p35837 a b)
theorem p35839 : (c4476 a b) = (c4464 a b) := tc_sym (p35838 a b)
theorem p35843 : (c1148 a b) = (c7661 a b) := tc_sym (p35715 a b)
theorem p35844 : (c4478 a b) = (c7662 a b) := tc_col a b (p35843 a b) (p15277 a b) (p33688 a b)
theorem p35845 : (c7662 a b) = (c4478 a b) := tc_sym (p35844 a b)
theorem p35846 : (c4533 a b) = (c7118 a b) := tc_sym (p35719 a b)
theorem p35847 : (c4532 a b) = (c7117 a b) := tc_col a b (p35846 a b) (p15452 a b) (p28451 a b)
theorem p35848 : (c7117 a b) = (c4532 a b) := tc_sym (p35847 a b)
theorem p35849 : (c4533 a b) = (c7118 a b) := tc_sym (p35719 a b)
theorem p35850 : (c4533 a b) * TCGen.eval a b TCGen.b = (c3468 a b) := tc_cong a b (p35849 a b) (p28452 a b) rfl
theorem p35851 : (c3468 a b) * TCGen.eval a b TCGen.B = (c4533 a b) := tc_inv a b (p35850 a b)
theorem p35852 : (c4467 a b) = (c7671 a b) := tc_sym (p35722 a b)
theorem p35853 : (c4466 a b) = (c7662 a b) := tc_col a b (p35852 a b) (p15241 a b) (p33720 a b)
theorem p35854 : (c4466 a b) = (c4478 a b) := tc_trans (p35853 a b) (p35845 a b)
theorem p35855 : (c4478 a b) = (c4466 a b) := tc_sym (p35854 a b)
theorem p35856 : (c4492 a b) = (c6068 a b) := tc_sym (p35725 a b)
theorem p35857 : (c4492 a b) * TCGen.eval a b TCGen.B = (c6067 a b) := tc_cong a b (p35856 a b) (p24273 a b) rfl
theorem p35858 : (c6067 a b) * TCGen.eval a b TCGen.b = (c4492 a b) := tc_inv a b (p35857 a b)
theorem p35859 : (c4499 a b) = (c7453 a b) := tc_sym (p35732 a b)
theorem p35860 : (c4499 a b) * TCGen.eval a b TCGen.A = (c4435 a b) := tc_cong a b (p35859 a b) (p34362 a b) rfl
theorem p35861 : (c4435 a b) * TCGen.eval a b TCGen.a = (c4499 a b) := tc_inv a b (p35860 a b)
theorem p35862 : (c1824 a b) = (c5528 a b) := tc_sym (p35741 a b)
theorem p35863 : (c1823 a b) = (c7339 a b) := tc_col a b (p35862 a b) (p5636 a b) (p32163 a b)
theorem p35864 : (c7339 a b) = (c1823 a b) := tc_sym (p35863 a b)
theorem p35865 : (c1824 a b) = (c5528 a b) := tc_sym (p35741 a b)
theorem p35866 : (c1824 a b) * TCGen.eval a b TCGen.b = (c932 a b) := tc_cong a b (p35865 a b) (p21606 a b) rfl
theorem p35867 : (c932 a b) * TCGen.eval a b TCGen.B = (c1824 a b) := tc_inv a b (p35866 a b)
theorem p35871 : (c4226 a b) = (c4433 a b) := tc_sym (p35763 a b)
theorem p35872 : (c4226 a b) * TCGen.eval a b TCGen.a = (c4432 a b) := tc_cong a b (p35871 a b) (p15131 a b) rfl
theorem p35873 : (c4432 a b) * TCGen.eval a b TCGen.A = (c4226 a b) := tc_inv a b (p35872 a b)
theorem p35874 : (c4226 a b) = (c4433 a b) := tc_sym (p35763 a b)
theorem p35875 : (c4226 a b) * TCGen.eval a b TCGen.A = (c1543 a b) := tc_cong a b (p35874 a b) (p34343 a b) rfl
theorem p35876 : (c1543 a b) * TCGen.eval a b TCGen.a = (c4226 a b) := tc_inv a b (p35875 a b)
theorem p35877 : (c4226 a b) = (c4433 a b) := tc_sym (p35763 a b)
theorem p35878 : (c4226 a b) * TCGen.eval a b TCGen.b = (c4790 a b) := tc_cong a b (p35877 a b) (p34346 a b) rfl
theorem p35879 : (c4790 a b) * TCGen.eval a b TCGen.B = (c4226 a b) := tc_inv a b (p35878 a b)
theorem p35880 : (c4226 a b) = (c4433 a b) := tc_sym (p35763 a b)
theorem p35881 : (c4225 a b) = (c4434 a b) := tc_col a b (p35880 a b) (p14455 a b) (p15132 a b)
theorem p35882 : (c4434 a b) = (c4225 a b) := tc_sym (p35881 a b)
theorem p35883 : (c4369 a b) = (c7674 a b) := tc_sym (p35766 a b)
theorem p35884 : (c4369 a b) * TCGen.eval a b TCGen.a = (c7675 a b) := tc_cong a b (p35883 a b) (p33728 a b) rfl
theorem p35885 : (c7675 a b) * TCGen.eval a b TCGen.A = (c4369 a b) := tc_inv a b (p35884 a b)
theorem p35886 : (c4137 a b) = (c7682 a b) := tc_sym (p35769 a b)
theorem p35887 : (c2143 a b) = (c7683 a b) := tc_col a b (p35886 a b) (p26891 a b) (p33746 a b)
theorem p35888 : (c7683 a b) = (c2143 a b) := tc_sym (p35887 a b)
theorem p35892 : (c3896 a b) = (c7608 a b) := tc_sym (p35775 a b)
theorem p35893 : (c4421 a b) = (c7609 a b) := tc_col a b (p35892 a b) (p19690 a b) (p33537 a b)
theorem p35894 : (c7609 a b) = (c4421 a b) := tc_sym (p35893 a b)
theorem p35895 : (c4411 a b) = (c7619 a b) := tc_sym (p35778 a b)
theorem p35896 : (c4410 a b) = (c7620 a b) := tc_col a b (p35895 a b) (p15071 a b) (p33571 a b)
theorem p35897 : (c7620 a b) = (c4410 a b) := tc_sym (p35896 a b)
theorem p35898 : (c673 a b) = (c6285 a b) := tc_sym (p35781 a b)
theorem p35899 : (c797 a b) = (c1339 a b) := tc_col a b (p35898 a b) (p2339 a b) (p24897 a b)
theorem p35900 : (c1339 a b) = (c797 a b) := tc_sym (p35899 a b)
theorem p35901 : (c673 a b) = (c6285 a b) := tc_sym (p35781 a b)
theorem p35902 : (c739 a b) = (c6296 a b) := tc_col a b (p35901 a b) (p2187 a b) (p28386 a b)
theorem p35903 : (c6296 a b) = (c739 a b) := tc_sym (p35902 a b)
theorem p35904 : (c1549 a b) = (c4428 a b) := tc_sym (p35787 a b)
theorem p35905 : (c5265 a b) = (c4427 a b) := tc_col a b (p35904 a b) (p19823 a b) (p15119 a b)
theorem p35906 : (c4427 a b) = (c5265 a b) := tc_sym (p35905 a b)
theorem p35907 : (c5265 a b) = (c4427 a b) := tc_sym (p35906 a b)
theorem p35908 : (c1537 a b) = (c7690 a b) := tc_sym (p35791 a b)
theorem p35909 : (c2869 a b) = (c7691 a b) := tc_col a b (p35908 a b) (p34240 a b) (p33766 a b)
theorem p35910 : (c7691 a b) = (c2869 a b) := tc_sym (p35909 a b)
theorem p35911 : (c1537 a b) = (c7690 a b) := tc_sym (p35791 a b)
theorem p35912 : (c1537 a b) * TCGen.eval a b TCGen.B = (c4247 a b) := tc_cong a b (p35911 a b) (p35784 a b) rfl
theorem p35913 : (c4247 a b) * TCGen.eval a b TCGen.b = (c1537 a b) := tc_inv a b (p35912 a b)
theorem p35914 : (c507 a b) = (c4452 a b) := tc_sym (p35797 a b)
theorem p35915 : (c4439 a b) = (c4453 a b) := tc_col a b (p35914 a b) (p15156 a b) (p15208 a b)
theorem p35916 : (c4453 a b) = (c4439 a b) := tc_sym (p35915 a b)
theorem p35917 : (c4464 a b) = (c5239 a b) := tc_sym (p35815 a b)
theorem p35918 : (c4465 a b) = (c5240 a b) := tc_col a b (p35917 a b) (p15236 a b) (p19389 a b)
theorem p35919 : (c5240 a b) = (c4465 a b) := tc_sym (p35918 a b)
theorem p35920 : (c4464 a b) = (c5239 a b) := tc_sym (p35815 a b)
theorem p35921 : (c4464 a b) * TCGen.eval a b TCGen.A = (c7663 a b) := tc_cong a b (p35920 a b) (p33693 a b) rfl
theorem p35922 : (c7663 a b) * TCGen.eval a b TCGen.a = (c4464 a b) := tc_inv a b (p35921 a b)
theorem p35923 : (c4469 a b) = (c7522 a b) := tc_sym (p35818 a b)
theorem p35924 : (c7474 a b) = (c4488 a b) := tc_col a b (p35923 a b) (p35374 a b) (p35181 a b)
theorem p35925 : (c4488 a b) = (c7474 a b) := tc_sym (p35924 a b)
theorem p35926 : (c7474 a b) = (c4488 a b) := tc_sym (p35925 a b)
theorem p35927 : (c7134 a b) = (c7558 a b) := tc_sym (p35821 a b)
theorem p35928 : (c7134 a b) * TCGen.eval a b TCGen.B = (c7557 a b) := tc_cong a b (p35927 a b) (p33359 a b) rfl
theorem p35930 : (c4347 a b) = (c5689 a b) := tc_sym (p35824 a b)
theorem p35931 : (c4347 a b) * TCGen.eval a b TCGen.b = (c5690 a b) := tc_cong a b (p35930 a b) (p22592 a b) rfl
theorem p35932 : (c5690 a b) * TCGen.eval a b TCGen.B = (c4347 a b) := tc_inv a b (p35931 a b)
theorem p35936 : (c4464 a b) = (c4476 a b) := tc_sym (p35839 a b)
theorem p35937 : (c4464 a b) * TCGen.eval a b TCGen.b = (c4475 a b) := tc_cong a b (p35936 a b) (p15271 a b) rfl
theorem p35938 : (c4475 a b) * TCGen.eval a b TCGen.B = (c4464 a b) := tc_inv a b (p35937 a b)
theorem p35939 : (c7662 a b) = (c4466 a b) := tc_trans (p35845 a b) (p35855 a b)
theorem p35940 : (c4466 a b) = (c7662 a b) := tc_sym (p35939 a b)
theorem p35941 : (c4466 a b) * TCGen.eval a b TCGen.a = (c7663 a b) := tc_cong a b (p35940 a b) (p33690 a b) rfl
theorem p35942 : (c7663 a b) * TCGen.eval a b TCGen.A = (c4466 a b) := tc_inv a b (p35941 a b)
theorem p35943 : (c4532 a b) = (c7117 a b) := tc_sym (p35848 a b)
theorem p35944 : (c4532 a b) * TCGen.eval a b TCGen.B = (c3294 a b) := tc_cong a b (p35943 a b) (p28449 a b) rfl
theorem p35945 : (c3294 a b) * TCGen.eval a b TCGen.b = (c4532 a b) := tc_inv a b (p35944 a b)
theorem p35946 : (c4466 a b) = (c4478 a b) := tc_sym (p35855 a b)
theorem p35947 : (c4466 a b) * TCGen.eval a b TCGen.B = (c1148 a b) := tc_cong a b (p35946 a b) (p15276 a b) rfl
theorem p35948 : (c1148 a b) * TCGen.eval a b TCGen.b = (c4466 a b) := tc_inv a b (p35947 a b)
theorem p35949 : (c1823 a b) = (c7339 a b) := tc_sym (p35864 a b)
theorem p35950 : (c1823 a b) * TCGen.eval a b TCGen.B = (c7338 a b) := tc_cong a b (p35949 a b) (p32161 a b) rfl
theorem p35951 : (c7338 a b) * TCGen.eval a b TCGen.b = (c1823 a b) := tc_inv a b (p35950 a b)
theorem p35952 : (c4225 a b) = (c4434 a b) := tc_sym (p35882 a b)
theorem p35953 : (c4225 a b) * TCGen.eval a b TCGen.a = (c4435 a b) := tc_cong a b (p35952 a b) (p15134 a b) rfl
theorem p35954 : (c4435 a b) * TCGen.eval a b TCGen.A = (c4225 a b) := tc_inv a b (p35953 a b)
theorem p35955 : (c4225 a b) = (c4434 a b) := tc_sym (p35882 a b)
theorem p35956 : (c4224 a b) = (c6185 a b) := tc_col a b (p35955 a b) (p14453 a b) (p34355 a b)
theorem p35957 : (c6185 a b) = (c4224 a b) := tc_sym (p35956 a b)
theorem p35958 : (c4225 a b) = (c4434 a b) := tc_sym (p35882 a b)
theorem p35959 : (c4225 a b) * TCGen.eval a b TCGen.B = (c4798 a b) := tc_cong a b (p35958 a b) (p34358 a b) rfl
theorem p35960 : (c4798 a b) * TCGen.eval a b TCGen.b = (c4225 a b) := tc_inv a b (p35959 a b)
theorem p35961 : (c2143 a b) = (c7683 a b) := tc_sym (p35888 a b)
theorem p35962 : (c4802 a b) = (c5222 a b) := tc_col a b (p35961 a b) (p16480 a b) (p35221 a b)
theorem p35963 : (c5222 a b) = (c4802 a b) := tc_sym (p35962 a b)
theorem p35964 : (c4421 a b) = (c7609 a b) := tc_sym (p35894 a b)
theorem p35965 : (c6378 a b) = (c7610 a b) := tc_col a b (p35964 a b) (p25374 a b) (p33539 a b)
theorem p35966 : (c7610 a b) = (c6378 a b) := tc_sym (p35965 a b)
theorem p35967 : (c4410 a b) = (c7620 a b) := tc_sym (p35897 a b)
theorem p35968 : (c4410 a b) * TCGen.eval a b TCGen.a = (c7621 a b) := tc_cong a b (p35967 a b) (p33573 a b) rfl
theorem p35969 : (c7621 a b) * TCGen.eval a b TCGen.A = (c4410 a b) := tc_inv a b (p35968 a b)
theorem p35970 : (c797 a b) = (c1339 a b) := tc_sym (p35900 a b)
theorem p35971 : (c810 a b) = (c3004 a b) := tc_col a b (p35970 a b) (p19340 a b) (p24740 a b)
theorem p35972 : (c3004 a b) = (c810 a b) := tc_sym (p35971 a b)
theorem p35973 : (c797 a b) = (c1339 a b) := tc_sym (p35900 a b)
theorem p35974 : (c5826 a b) = (c1340 a b) := tc_col a b (p35973 a b) (p23307 a b) (p4025 a b)
theorem p35975 : (c1340 a b) = (c5826 a b) := tc_sym (p35974 a b)
theorem p35976 : (c5826 a b) = (c1340 a b) := tc_sym (p35975 a b)
theorem p35977 : (c797 a b) = (c1339 a b) := tc_sym (p35900 a b)
theorem p35978 : (c797 a b) * TCGen.eval a b TCGen.B = (c1285 a b) := tc_cong a b (p35977 a b) (p4024 a b) rfl
theorem p35979 : (c1285 a b) * TCGen.eval a b TCGen.b = (c797 a b) := tc_inv a b (p35978 a b)
theorem p35980 : (c739 a b) = (c6296 a b) := tc_sym (p35903 a b)
theorem p35981 : (c810 a b) = (c6295 a b) := tc_col a b (p35980 a b) (p20753 a b) (p24980 a b)
theorem p35982 : (c6295 a b) = (c810 a b) := tc_sym (p35981 a b)
theorem p35983 : (c4427 a b) = (c5265 a b) := tc_sym (p35907 a b)
theorem p35984 : (c4427 a b) * TCGen.eval a b TCGen.a = (c5266 a b) := tc_cong a b (p35983 a b) (p19825 a b) rfl
theorem p35985 : (c5266 a b) * TCGen.eval a b TCGen.A = (c4427 a b) := tc_inv a b (p35984 a b)
theorem p35986 : (c4427 a b) = (c5265 a b) := tc_sym (p35907 a b)
theorem p35987 : (c4427 a b) * TCGen.eval a b TCGen.A = (c1549 a b) := tc_cong a b (p35986 a b) (p19824 a b) rfl
theorem p35988 : (c1549 a b) * TCGen.eval a b TCGen.a = (c4427 a b) := tc_inv a b (p35987 a b)
theorem p35989 : (c2869 a b) = (c7691 a b) := tc_sym (p35910 a b)
theorem p35990 : (c2868 a b) = (c7692 a b) := tc_col a b (p35989 a b) (p9439 a b) (p33768 a b)
theorem p35991 : (c7692 a b) = (c2868 a b) := tc_sym (p35990 a b)
theorem p35992 : (c4439 a b) = (c4453 a b) := tc_sym (p35916 a b)
theorem p35993 : (c4439 a b) * TCGen.eval a b TCGen.a = (c1101 a b) := tc_cong a b (p35992 a b) (p15383 a b) rfl
theorem p35994 : (c1101 a b) * TCGen.eval a b TCGen.A = (c4439 a b) := tc_inv a b (p35993 a b)
theorem p35995 : (c4439 a b) = (c4453 a b) := tc_sym (p35916 a b)
theorem p35996 : (c4439 a b) * TCGen.eval a b TCGen.b = (c4568 a b) := tc_cong a b (p35995 a b) (p15596 a b) rfl
theorem p35997 : (c4568 a b) * TCGen.eval a b TCGen.B = (c4439 a b) := tc_inv a b (p35996 a b)
theorem p35998 : (c4439 a b) = (c4453 a b) := tc_sym (p35916 a b)
theorem p35999 : (c7717 a b) = (c4623 a b) := tc_col a b (p35998 a b) (p35802 a b) (p15990 a b)
theorem p36000 : (c4623 a b) = (c7717 a b) := tc_sym (p35999 a b)
theorem p36001 : (c7717 a b) = (c4623 a b) := tc_sym (p36000 a b)
theorem p36002 : (c4465 a b) = (c5240 a b) := tc_sym (p35919 a b)
theorem p36003 : (c4466 a b) = (c6148 a b) := tc_col a b (p36002 a b) (p15238 a b) (p24492 a b)
theorem p36004 : (c6148 a b) = (c4466 a b) := tc_sym (p36003 a b)
theorem p36005 : (c4465 a b) = (c5240 a b) := tc_sym (p35919 a b)
theorem p36006 : (c7013 a b) = (c2357 a b) := tc_col a b (p36005 a b) (p27992 a b) (p19391 a b)
theorem p36007 : (c2357 a b) = (c7013 a b) := tc_sym (p36006 a b)
theorem p36008 : (c7013 a b) = (c2357 a b) := tc_sym (p36007 a b)
theorem p36009 : (c4488 a b) = (c7474 a b) := tc_sym (p35926 a b)
theorem p36010 : (c4488 a b) * TCGen.eval a b TCGen.a = (c4469 a b) := tc_cong a b (p36009 a b) (p35375 a b) rfl
theorem p36011 : (c4469 a b) * TCGen.eval a b TCGen.A = (c4488 a b) := tc_inv a b (p36010 a b)
theorem p36012 : (c4488 a b) = (c7474 a b) := tc_sym (p35926 a b)
theorem p36013 : (c4489 a b) = (c7473 a b) := tc_col a b (p36012 a b) (p15300 a b) (p33113 a b)
theorem p36014 : (c7473 a b) = (c4489 a b) := tc_sym (p36013 a b)
theorem p36015 : (c4224 a b) = (c6185 a b) := tc_sym (p35957 a b)
theorem p36016 : (c4224 a b) * TCGen.eval a b TCGen.B = (c6184 a b) := tc_cong a b (p36015 a b) (p24595 a b) rfl
theorem p36017 : (c6184 a b) * TCGen.eval a b TCGen.b = (c4224 a b) := tc_inv a b (p36016 a b)
theorem p36018 : (c4802 a b) = (c5222 a b) := tc_sym (p35963 a b)
theorem p36019 : (c4803 a b) = (c6193 a b) := tc_col a b (p36018 a b) (p16482 a b) (p35217 a b)
theorem p36020 : (c6193 a b) = (c4803 a b) := tc_sym (p36019 a b)
theorem p36021 : (c4802 a b) = (c5222 a b) := tc_sym (p35963 a b)
theorem p36022 : (c5228 a b) = (c5221 a b) := tc_col a b (p36021 a b) (p26902 a b) (p18880 a b)
theorem p36023 : (c5221 a b) = (c5228 a b) := tc_sym (p36022 a b)
theorem p36024 : (c5228 a b) = (c5221 a b) := tc_sym (p36023 a b)
theorem p36025 : (c4802 a b) = (c5222 a b) := tc_sym (p35963 a b)
theorem p36026 : (c4802 a b) * TCGen.eval a b TCGen.b = (c5223 a b) := tc_cong a b (p36025 a b) (p18881 a b) rfl
theorem p36027 : (c5223 a b) * TCGen.eval a b TCGen.B = (c4802 a b) := tc_inv a b (p36026 a b)
theorem p36028 : (c6378 a b) = (c7610 a b) := tc_sym (p35966 a b)
theorem p36029 : (c6378 a b) * TCGen.eval a b TCGen.a = (c3727 a b) := tc_cong a b (p36028 a b) (p34903 a b) rfl
theorem p36034 : (c810 a b) = (c3004 a b) := tc_sym (p35972 a b)
theorem p36035 : (c5451 a b) = (c2606 a b) := tc_col a b (p36034 a b) (p21100 a b) (p9874 a b)
theorem p36036 : (c2606 a b) = (c5451 a b) := tc_sym (p36035 a b)
theorem p36037 : (c5451 a b) = (c2606 a b) := tc_sym (p36036 a b)
theorem p36038 : (c810 a b) = (c3004 a b) := tc_sym (p35972 a b)
theorem p36039 : (c848 a b) = (c3003 a b) := tc_col a b (p36038 a b) (p20755 a b) (p9873 a b)
theorem p36040 : (c3003 a b) = (c848 a b) := tc_sym (p36039 a b)
theorem p36041 : (c1340 a b) = (c5826 a b) := tc_sym (p35976 a b)
theorem p36042 : (c7716 a b) = (c5827 a b) := tc_col a b (p36041 a b) (p34156 a b) (p23309 a b)
theorem p36043 : (c5827 a b) = (c7716 a b) := tc_sym (p36042 a b)
theorem p36044 : (c7716 a b) = (c5827 a b) := tc_sym (p36043 a b)
theorem p36045 : (c1340 a b) = (c5826 a b) := tc_sym (p35976 a b)
theorem p36046 : (c1340 a b) * TCGen.eval a b TCGen.B = (c797 a b) := tc_cong a b (p36045 a b) (p23308 a b) rfl
theorem p36047 : (c797 a b) * TCGen.eval a b TCGen.b = (c1340 a b) := tc_inv a b (p36046 a b)
theorem p36048 : (c810 a b) = (c6295 a b) := tc_sym (p35982 a b)
theorem p36049 : (c5451 a b) = (c6294 a b) := tc_col a b (p36048 a b) (p21100 a b) (p24978 a b)
theorem p36050 : (c2606 a b) = (c5451 a b) := tc_sym (p36037 a b)
theorem p36051 : (c2606 a b) = (c6294 a b) := tc_trans (p36050 a b) (p36049 a b)
theorem p36052 : (c6294 a b) = (c2606 a b) := tc_sym (p36051 a b)
theorem p36053 : (c2868 a b) = (c7692 a b) := tc_sym (p35991 a b)
theorem p36054 : (c7726 a b) = (c7733 a b) := tc_col a b (p36053 a b) (p34266 a b) (p34284 a b)
theorem p36055 : (c7733 a b) = (c7726 a b) := tc_sym (p36054 a b)
theorem p36056 : (c2868 a b) = (c7692 a b) := tc_sym (p35991 a b)
theorem p36057 : (c2868 a b) * TCGen.eval a b TCGen.b = (c7631 a b) := tc_cong a b (p36056 a b) (p33770 a b) rfl
theorem p36058 : (c7631 a b) * TCGen.eval a b TCGen.B = (c2868 a b) := tc_inv a b (p36057 a b)
theorem p36059 : (c4623 a b) = (c7717 a b) := tc_sym (p36001 a b)
theorem p36060 : (c7416 a b) = (c3844 a b) := tc_col a b (p36059 a b) (p32728 a b) (p34134 a b)
theorem p36061 : (c3844 a b) = (c7416 a b) := tc_sym (p36060 a b)
theorem p36062 : (c7416 a b) = (c3844 a b) := tc_sym (p36061 a b)
theorem p36063 : (c4623 a b) = (c7717 a b) := tc_sym (p36001 a b)
theorem p36064 : (c4623 a b) * TCGen.eval a b TCGen.b = (c4439 a b) := tc_cong a b (p36063 a b) (p35803 a b) rfl
theorem p36065 : (c4439 a b) * TCGen.eval a b TCGen.B = (c4623 a b) := tc_inv a b (p36064 a b)
theorem p36066 : (c4466 a b) = (c6148 a b) := tc_sym (p36004 a b)
theorem p36067 : (c4467 a b) = (c6149 a b) := tc_col a b (p36066 a b) (p15240 a b) (p24494 a b)
theorem p36068 : (c6149 a b) = (c4467 a b) := tc_sym (p36067 a b)
theorem p36069 : (c2357 a b) = (c7013 a b) := tc_sym (p36008 a b)
theorem p36070 : (c2357 a b) * TCGen.eval a b TCGen.a = (c7012 a b) := tc_cong a b (p36069 a b) (p27990 a b) rfl
theorem p36071 : (c7012 a b) * TCGen.eval a b TCGen.A = (c2357 a b) := tc_inv a b (p36070 a b)
theorem p36072 : (c2357 a b) = (c7013 a b) := tc_sym (p36008 a b)
theorem p36073 : (c2357 a b) * TCGen.eval a b TCGen.B = (c4465 a b) := tc_cong a b (p36072 a b) (p27991 a b) rfl
theorem p36074 : (c4465 a b) * TCGen.eval a b TCGen.b = (c2357 a b) := tc_inv a b (p36073 a b)
theorem p36075 : (c4489 a b) = (c7473 a b) := tc_sym (p36014 a b)
theorem p36076 : (c3218 a b) = (c7472 a b) := tc_col a b (p36075 a b) (p35568 a b) (p33111 a b)
theorem p36077 : (c7472 a b) = (c3218 a b) := tc_sym (p36076 a b)
theorem p36078 : (c4803 a b) = (c6193 a b) := tc_sym (p36020 a b)
theorem p36079 : (c4803 a b) * TCGen.eval a b TCGen.b = (c6194 a b) := tc_cong a b (p36078 a b) (p24614 a b) rfl
theorem p36080 : (c6194 a b) * TCGen.eval a b TCGen.B = (c4803 a b) := tc_inv a b (p36079 a b)
theorem p36081 : (c5221 a b) = (c5228 a b) := tc_sym (p36024 a b)
theorem p36082 : (c5221 a b) * TCGen.eval a b TCGen.a = (c4802 a b) := tc_cong a b (p36081 a b) (p26903 a b) rfl
theorem p36087 : (c5221 a b) = (c5228 a b) := tc_sym (p36024 a b)
theorem p36088 : (c6999 a b) = (c6723 a b) := tc_col a b (p36087 a b) (p30897 a b) (p27059 a b)
theorem p36089 : (c6723 a b) = (c6999 a b) := tc_sym (p36088 a b)
theorem p36090 : (c6999 a b) = (c6723 a b) := tc_sym (p36089 a b)
theorem p36091 : (c2606 a b) = (c5451 a b) := tc_sym (p36037 a b)
theorem p36092 : (c315 a b) = (c5450 a b) := tc_col a b (p36091 a b) (p8586 a b) (p21098 a b)
theorem p36093 : (c5450 a b) = (c315 a b) := tc_sym (p36092 a b)
theorem p36094 : (c2606 a b) = (c5451 a b) := tc_sym (p36037 a b)
theorem p36095 : (c2606 a b) * TCGen.eval a b TCGen.B = (c810 a b) := tc_cong a b (p36094 a b) (p21099 a b) rfl
theorem p36096 : (c810 a b) * TCGen.eval a b TCGen.b = (c2606 a b) := tc_inv a b (p36095 a b)
theorem p36097 : (c848 a b) = (c3003 a b) := tc_sym (p36040 a b)
theorem p36098 : (c847 a b) = (c5699 a b) := tc_col a b (p36097 a b) (p2487 a b) (p24745 a b)
theorem p36099 : (c5699 a b) = (c847 a b) := tc_sym (p36098 a b)
theorem p36100 : (c848 a b) = (c3003 a b) := tc_sym (p36040 a b)
theorem p36101 : (c5407 a b) = (c3002 a b) := tc_col a b (p36100 a b) (p20983 a b) (p9871 a b)
theorem p36102 : (c3002 a b) = (c5407 a b) := tc_sym (p36101 a b)
theorem p36103 : (c5407 a b) = (c3002 a b) := tc_sym (p36102 a b)
theorem p36104 : (c848 a b) = (c3003 a b) := tc_sym (p36040 a b)
theorem p36105 : (c848 a b) * TCGen.eval a b TCGen.B = (c3008 a b) := tc_cong a b (p36104 a b) (p34194 a b) rfl
theorem p36106 : (c3008 a b) * TCGen.eval a b TCGen.b = (c848 a b) := tc_inv a b (p36105 a b)
theorem p36107 : (c5827 a b) = (c7716 a b) := tc_sym (p36044 a b)
theorem p36108 : (c5827 a b) * TCGen.eval a b TCGen.a = (c1340 a b) := tc_cong a b (p36107 a b) (p34157 a b) rfl
theorem p36109 : (c1340 a b) * TCGen.eval a b TCGen.A = (c5827 a b) := tc_inv a b (p36108 a b)
theorem p36110 : (c5827 a b) = (c7716 a b) := tc_sym (p36044 a b)
theorem p36111 : (c5828 a b) = (c7715 a b) := tc_col a b (p36110 a b) (p23311 a b) (p34130 a b)
theorem p36112 : (c7715 a b) = (c5828 a b) := tc_sym (p36111 a b)
theorem p36113 : (c2606 a b) = (c6294 a b) := tc_sym (p36052 a b)
theorem p36114 : (c3022 a b) = (c3116 a b) := tc_col a b (p36113 a b) (p9919 a b) (p24976 a b)
theorem p36115 : (c3116 a b) = (c3022 a b) := tc_sym (p36114 a b)
theorem p36116 : (c7726 a b) = (c7733 a b) := tc_sym (p36055 a b)
theorem p36117 : (c7727 a b) = (c7734 a b) := tc_col a b (p36116 a b) (p34268 a b) (p34286 a b)
theorem p36118 : (c7734 a b) = (c7727 a b) := tc_sym (p36117 a b)
theorem p36119 : (c3844 a b) = (c7416 a b) := tc_sym (p36062 a b)
theorem p36120 : (c3844 a b) * TCGen.eval a b TCGen.a = (c4623 a b) := tc_cong a b (p36119 a b) (p32729 a b) rfl
theorem p36121 : (c4623 a b) * TCGen.eval a b TCGen.A = (c3844 a b) := tc_inv a b (p36120 a b)
theorem p36122 : (c3844 a b) = (c7416 a b) := tc_sym (p36062 a b)
theorem p36123 : (c3843 a b) = (c4126 a b) := tc_col a b (p36122 a b) (p12686 a b) (p32730 a b)
theorem p36124 : (c4126 a b) = (c3843 a b) := tc_sym (p36123 a b)
theorem p36125 : (c4467 a b) = (c6149 a b) := tc_sym (p36068 a b)
theorem p36126 : (c4658 a b) = (c6150 a b) := tc_col a b (p36125 a b) (p16086 a b) (p24496 a b)
theorem p36127 : (c6150 a b) = (c4658 a b) := tc_sym (p36126 a b)
theorem p36128 : (c3218 a b) = (c7472 a b) := tc_sym (p36077 a b)
theorem p36129 : (c3217 a b) = (c7471 a b) := tc_col a b (p36128 a b) (p10488 a b) (p33109 a b)
theorem p36130 : (c7471 a b) = (c3217 a b) := tc_sym (p36129 a b)
theorem p36134 : (c6723 a b) = (c6999 a b) := tc_sym (p36090 a b)
theorem p36135 : (c6723 a b) * TCGen.eval a b TCGen.A = (c6998 a b) := tc_cong a b (p36134 a b) (p27958 a b) rfl
theorem p36137 : (c6723 a b) = (c6999 a b) := tc_sym (p36090 a b)
theorem p36138 : (c6723 a b) * TCGen.eval a b TCGen.B = (c5221 a b) := tc_cong a b (p36137 a b) (p30898 a b) rfl
theorem p36140 : (c315 a b) = (c5450 a b) := tc_sym (p36093 a b)
theorem p36141 : (c314 a b) = (c5449 a b) := tc_col a b (p36140 a b) (p825 a b) (p21096 a b)
theorem p36142 : (c5449 a b) = (c314 a b) := tc_sym (p36141 a b)
theorem p36143 : (c847 a b) = (c5699 a b) := tc_sym (p36099 a b)
theorem p36144 : (c847 a b) * TCGen.eval a b TCGen.b = (c5700 a b) := tc_cong a b (p36143 a b) (p22764 a b) rfl
theorem p36145 : (c5700 a b) * TCGen.eval a b TCGen.B = (c847 a b) := tc_inv a b (p36144 a b)
theorem p36146 : (c3002 a b) = (c5407 a b) := tc_sym (p36103 a b)
theorem p36147 : (c3002 a b) * TCGen.eval a b TCGen.a = (c848 a b) := tc_cong a b (p36146 a b) (p20982 a b) rfl
theorem p36148 : (c848 a b) * TCGen.eval a b TCGen.A = (c3002 a b) := tc_inv a b (p36147 a b)
theorem p36149 : (c3002 a b) = (c5407 a b) := tc_sym (p36103 a b)
theorem p36150 : (c3002 a b) * TCGen.eval a b TCGen.A = (c5408 a b) := tc_cong a b (p36149 a b) (p20980 a b) rfl
theorem p36151 : (c5408 a b) * TCGen.eval a b TCGen.a = (c3002 a b) := tc_inv a b (p36150 a b)
theorem p36152 : (c3002 a b) = (c5407 a b) := tc_sym (p36103 a b)
theorem p36153 : (c3001 a b) = (c5399 a b) := tc_col a b (p36152 a b) (p9869 a b) (p20979 a b)
theorem p36154 : (c5399 a b) = (c3001 a b) := tc_sym (p36153 a b)
theorem p36155 : (c5828 a b) = (c7715 a b) := tc_sym (p36112 a b)
theorem p36156 : (c5828 a b) * TCGen.eval a b TCGen.A = (c7714 a b) := tc_cong a b (p36155 a b) (p34128 a b) rfl
theorem p36157 : (c7714 a b) * TCGen.eval a b TCGen.a = (c5828 a b) := tc_inv a b (p36156 a b)
theorem p36158 : (c3022 a b) = (c3116 a b) := tc_sym (p36115 a b)
theorem p36159 : (c6246 a b) = (c1381 a b) := tc_col a b (p36158 a b) (p24766 a b) (p10174 a b)
theorem p36160 : (c1381 a b) = (c6246 a b) := tc_sym (p36159 a b)
theorem p36161 : (c6246 a b) = (c1381 a b) := tc_sym (p36160 a b)
theorem p36162 : (c3022 a b) = (c3116 a b) := tc_sym (p36115 a b)
theorem p36163 : (c3030 a b) = (c3117 a b) := tc_col a b (p36162 a b) (p9950 a b) (p10175 a b)
theorem p36164 : (c3117 a b) = (c3030 a b) := tc_sym (p36163 a b)
theorem p36165 : (c3022 a b) = (c3116 a b) := tc_sym (p36115 a b)
theorem p36166 : (c3021 a b) = (c3123 a b) := tc_col a b (p36165 a b) (p9917 a b) (p10189 a b)
theorem p36167 : (c3123 a b) = (c3021 a b) := tc_sym (p36166 a b)
theorem p36168 : (c7727 a b) = (c7734 a b) := tc_sym (p36118 a b)
theorem p36169 : (c7727 a b) * TCGen.eval a b TCGen.B = (c7735 a b) := tc_cong a b (p36168 a b) (p34288 a b) rfl
theorem p36171 : (c3843 a b) = (c4126 a b) := tc_sym (p36124 a b)
theorem p36172 : (c3692 a b) = (c3740 a b) := tc_col a b (p36171 a b) (p29265 a b) (p32479 a b)
theorem p36173 : (c3740 a b) = (c3692 a b) := tc_sym (p36172 a b)
theorem p36174 : (c3843 a b) = (c4126 a b) := tc_sym (p36124 a b)
theorem p36175 : (c3842 a b) = (c3800 a b) := tc_col a b (p36174 a b) (p12684 a b) (p35750 a b)
theorem p36176 : (c3800 a b) = (c3842 a b) := tc_sym (p36175 a b)
theorem p36177 : (c3842 a b) = (c3800 a b) := tc_sym (p36176 a b)
theorem p36178 : (c3843 a b) = (c4126 a b) := tc_sym (p36124 a b)
theorem p36179 : (c3843 a b) * TCGen.eval a b TCGen.B = (c4125 a b) := tc_cong a b (p36178 a b) (p14052 a b) rfl
theorem p36180 : (c4125 a b) * TCGen.eval a b TCGen.b = (c3843 a b) := tc_inv a b (p36179 a b)
theorem p36181 : (c4658 a b) = (c6150 a b) := tc_sym (p36127 a b)
theorem p36182 : (c4657 a b) = (c6151 a b) := tc_col a b (p36181 a b) (p16084 a b) (p24498 a b)
theorem p36183 : (c6151 a b) = (c4657 a b) := tc_sym (p36182 a b)
theorem p36184 : (c3217 a b) = (c7471 a b) := tc_sym (p36130 a b)
theorem p36185 : (c3217 a b) * TCGen.eval a b TCGen.A = (c7470 a b) := tc_cong a b (p36184 a b) (p33107 a b) rfl
theorem p36187 : (c314 a b) = (c5449 a b) := tc_sym (p36142 a b)
theorem p36188 : (c894 a b) = (c5448 a b) := tc_col a b (p36187 a b) (p2605 a b) (p21094 a b)
theorem p36189 : (c5448 a b) = (c894 a b) := tc_sym (p36188 a b)
theorem p36190 : (c3001 a b) = (c5399 a b) := tc_sym (p36154 a b)
theorem p36191 : (c3001 a b) * TCGen.eval a b TCGen.a = (c5400 a b) := tc_cong a b (p36190 a b) (p20761 a b) rfl
theorem p36192 : (c5400 a b) * TCGen.eval a b TCGen.A = (c3001 a b) := tc_inv a b (p36191 a b)
theorem p36193 : (c3001 a b) = (c5399 a b) := tc_sym (p36154 a b)
theorem p36194 : (c3001 a b) * TCGen.eval a b TCGen.A = (c884 a b) := tc_cong a b (p36193 a b) (p20760 a b) rfl
theorem p36195 : (c884 a b) * TCGen.eval a b TCGen.a = (c3001 a b) := tc_inv a b (p36194 a b)
theorem p36196 : (c1381 a b) = (c6246 a b) := tc_sym (p36161 a b)
theorem p36197 : (c1381 a b) * TCGen.eval a b TCGen.a = (c3022 a b) := tc_cong a b (p36196 a b) (p24765 a b) rfl
theorem p36198 : (c3022 a b) * TCGen.eval a b TCGen.A = (c1381 a b) := tc_inv a b (p36197 a b)
theorem p36199 : (c1381 a b) = (c6246 a b) := tc_sym (p36161 a b)
theorem p36200 : (c2607 a b) = (c6245 a b) := tc_col a b (p36199 a b) (p8597 a b) (p24764 a b)
theorem p36201 : (c6245 a b) = (c2607 a b) := tc_sym (p36200 a b)
theorem p36202 : (c3030 a b) = (c3117 a b) := tc_sym (p36164 a b)
theorem p36203 : (c3029 a b) = (c3118 a b) := tc_col a b (p36202 a b) (p9948 a b) (p10177 a b)
theorem p36204 : (c3118 a b) = (c3029 a b) := tc_sym (p36203 a b)
theorem p36205 : (c3021 a b) = (c3123 a b) := tc_sym (p36167 a b)
theorem p36206 : (c6871 a b) = (c6765 a b) := tc_col a b (p36205 a b) (p27598 a b) (p27284 a b)
theorem p36207 : (c6765 a b) = (c6871 a b) := tc_sym (p36206 a b)
theorem p36208 : (c6871 a b) = (c6765 a b) := tc_sym (p36207 a b)
theorem p36209 : (c3021 a b) = (c3123 a b) := tc_sym (p36167 a b)
theorem p36210 : (c3020 a b) = (c3124 a b) := tc_col a b (p36209 a b) (p9915 a b) (p10191 a b)
theorem p36211 : (c3124 a b) = (c3020 a b) := tc_sym (p36210 a b)
theorem p36212 : (c3692 a b) = (c3740 a b) := tc_sym (p36173 a b)
theorem p36213 : (c3691 a b) = (c3741 a b) := tc_col a b (p36212 a b) (p12245 a b) (p12374 a b)
theorem p36214 : (c3741 a b) = (c3691 a b) := tc_sym (p36213 a b)
theorem p36215 : (c3692 a b) = (c3740 a b) := tc_sym (p36173 a b)
theorem p36216 : (c3692 a b) * TCGen.eval a b TCGen.b = (c3739 a b) := tc_cong a b (p36215 a b) (p12373 a b) rfl
theorem p36217 : (c3739 a b) * TCGen.eval a b TCGen.B = (c3692 a b) := tc_inv a b (p36216 a b)
theorem p36218 : (c3800 a b) = (c3842 a b) := tc_sym (p36177 a b)
theorem p36219 : (c3800 a b) * TCGen.eval a b TCGen.a = (c3843 a b) := tc_cong a b (p36218 a b) (p12683 a b) rfl
theorem p36220 : (c3843 a b) * TCGen.eval a b TCGen.A = (c3800 a b) := tc_inv a b (p36219 a b)
theorem p36221 : (c3800 a b) * TCGen.eval a b TCGen.A = (c3691 a b) := tc_cong a b rfl (p35752 a b) (p36214 a b)
theorem p36222 : (c3691 a b) * TCGen.eval a b TCGen.a = (c3800 a b) := tc_inv a b (p36221 a b)
theorem p36223 : (c3800 a b) = (c3842 a b) := tc_sym (p36177 a b)
theorem p36224 : (c3801 a b) = (c3841 a b) := tc_col a b (p36223 a b) (p12529 a b) (p12682 a b)
theorem p36225 : (c3841 a b) = (c3801 a b) := tc_sym (p36224 a b)
theorem p36226 : (c3800 a b) = (c3842 a b) := tc_sym (p36177 a b)
theorem p36227 : (c2545 a b) = (c6689 a b) := tc_col a b (p36226 a b) (p35755 a b) (p26692 a b)
theorem p36228 : (c6689 a b) = (c2545 a b) := tc_sym (p36227 a b)
theorem p36229 : (c4657 a b) = (c6151 a b) := tc_sym (p36183 a b)
theorem p36230 : (c6303 a b) = (c6108 a b) := tc_col a b (p36229 a b) (p25831 a b) (p24500 a b)
theorem p36231 : (c6108 a b) = (c6303 a b) := tc_sym (p36230 a b)
theorem p36232 : (c6303 a b) = (c6108 a b) := tc_sym (p36231 a b)
theorem p36233 : (c894 a b) = (c5448 a b) := tc_sym (p36189 a b)
theorem p36234 : (c719 a b) = (c5447 a b) := tc_col a b (p36233 a b) (p8653 a b) (p21092 a b)
theorem p36235 : (c5447 a b) = (c719 a b) := tc_sym (p36234 a b)
theorem p36236 : (c2607 a b) = (c6245 a b) := tc_sym (p36201 a b)
theorem p36237 : (c2835 a b) = (c6244 a b) := tc_col a b (p36236 a b) (p9331 a b) (p24762 a b)
theorem p36238 : (c6244 a b) = (c2835 a b) := tc_sym (p36237 a b)
theorem p36239 : (c3029 a b) = (c3118 a b) := tc_sym (p36204 a b)
theorem p36240 : (c3029 a b) * TCGen.eval a b TCGen.a = (c3119 a b) := tc_cong a b (p36239 a b) (p10179 a b) rfl
theorem p36241 : (c3119 a b) * TCGen.eval a b TCGen.A = (c3029 a b) := tc_inv a b (p36240 a b)
theorem p36242 : (c6765 a b) = (c6871 a b) := tc_sym (p36208 a b)
theorem p36243 : (c6765 a b) * TCGen.eval a b TCGen.A = (c3021 a b) := tc_cong a b (p36242 a b) (p27599 a b) rfl
theorem p36244 : (c3021 a b) * TCGen.eval a b TCGen.a = (c6765 a b) := tc_inv a b (p36243 a b)
theorem p36245 : (c6765 a b) = (c6871 a b) := tc_sym (p36208 a b)
theorem p36246 : (c6765 a b) * TCGen.eval a b TCGen.b = (c6872 a b) := tc_cong a b (p36245 a b) (p27600 a b) rfl
theorem p36247 : (c6872 a b) * TCGen.eval a b TCGen.B = (c6765 a b) := tc_inv a b (p36246 a b)
theorem p36248 : (c3020 a b) = (c3124 a b) := tc_sym (p36211 a b)
theorem p36249 : (c3020 a b) * TCGen.eval a b TCGen.a = (c3125 a b) := tc_cong a b (p36248 a b) (p10193 a b) rfl
theorem p36251 : (c3800 a b) * TCGen.eval a b TCGen.A = (c3691 a b) := tc_inv a b (p36222 a b)
theorem p36252 : (c3691 a b) = (c3741 a b) := tc_sym (p36214 a b)
theorem p36253 : (c4916 a b) = (c3742 a b) := tc_col a b (p36252 a b) (p29417 a b) (p12376 a b)
theorem p36254 : (c3742 a b) = (c4916 a b) := tc_sym (p36253 a b)
theorem p36255 : (c4916 a b) = (c3742 a b) := tc_sym (p36254 a b)
theorem p36256 : (c3801 a b) = (c3841 a b) := tc_sym (p36225 a b)
theorem p36257 : (c3801 a b) * TCGen.eval a b TCGen.a = (c2951 a b) := tc_cong a b (p36256 a b) (p28801 a b) rfl
theorem p36258 : (c2951 a b) * TCGen.eval a b TCGen.A = (c3801 a b) := tc_inv a b (p36257 a b)
theorem p36259 : (c3801 a b) = (c3841 a b) := tc_sym (p36225 a b)
theorem p36260 : (c803 a b) = (c7079 a b) := tc_col a b (p36259 a b) (p34114 a b) (p28804 a b)
theorem p36261 : (c7079 a b) = (c803 a b) := tc_sym (p36260 a b)
theorem p36262 : (c3801 a b) = (c3841 a b) := tc_sym (p36225 a b)
theorem p36263 : (c3801 a b) * TCGen.eval a b TCGen.b = (c2544 a b) := tc_cong a b (p36262 a b) (p28807 a b) rfl
theorem p36264 : (c2544 a b) * TCGen.eval a b TCGen.B = (c3801 a b) := tc_inv a b (p36263 a b)
theorem p36265 : (c2545 a b) = (c6689 a b) := tc_sym (p36228 a b)
theorem p36266 : (c2913 a b) = (c6688 a b) := tc_col a b (p36265 a b) (p18356 a b) (p26690 a b)
theorem p36267 : (c6688 a b) = (c2913 a b) := tc_sym (p36266 a b)
theorem p36268 : (c6108 a b) = (c6303 a b) := tc_sym (p36232 a b)
theorem p36269 : (c6108 a b) * TCGen.eval a b TCGen.A = (c4657 a b) := tc_cong a b (p36268 a b) (p25832 a b) rfl
theorem p36270 : (c4657 a b) * TCGen.eval a b TCGen.a = (c6108 a b) := tc_inv a b (p36269 a b)
theorem p36271 : (c6108 a b) = (c6303 a b) := tc_sym (p36232 a b)
theorem p36272 : (c6034 a b) = (c6168 a b) := tc_col a b (p36271 a b) (p24382 a b) (p25252 a b)
theorem p36273 : (c6168 a b) = (c6034 a b) := tc_sym (p36272 a b)
theorem p36277 : (c719 a b) = (c5447 a b) := tc_sym (p36235 a b)
theorem p36278 : (c2309 a b) = (c5446 a b) := tc_col a b (p36277 a b) (p18268 a b) (p21090 a b)
theorem p36279 : (c5446 a b) = (c2309 a b) := tc_sym (p36278 a b)
theorem p36280 : (c2835 a b) = (c6244 a b) := tc_sym (p36238 a b)
theorem p36281 : (c2898 a b) = (c6243 a b) := tc_col a b (p36280 a b) (p20894 a b) (p24760 a b)
theorem p36282 : (c6243 a b) = (c2898 a b) := tc_sym (p36281 a b)
theorem p36283 : (c3742 a b) = (c4916 a b) := tc_sym (p36255 a b)
theorem p36284 : (c3743 a b) = (c4915 a b) := tc_col a b (p36283 a b) (p12378 a b) (p16804 a b)
theorem p36285 : (c4915 a b) = (c3743 a b) := tc_sym (p36284 a b)
theorem p36286 : (c3742 a b) = (c4916 a b) := tc_sym (p36255 a b)
theorem p36287 : (c3742 a b) * TCGen.eval a b TCGen.B = (c3691 a b) := tc_cong a b (p36286 a b) (p29418 a b) rfl
theorem p36288 : (c3691 a b) * TCGen.eval a b TCGen.b = (c3742 a b) := tc_inv a b (p36287 a b)
theorem p36289 : (c803 a b) = (c7079 a b) := tc_sym (p36261 a b)
theorem p36290 : (c804 a b) = (c7078 a b) := tc_col a b (p36289 a b) (p2374 a b) (p28242 a b)
theorem p36291 : (c7078 a b) = (c804 a b) := tc_sym (p36290 a b)
theorem p36292 : (c803 a b) = (c7079 a b) := tc_sym (p36261 a b)
theorem p36293 : (c768 a b) = (c7502 a b) := tc_col a b (p36292 a b) (p2373 a b) (p33191 a b)
theorem p36294 : (c7502 a b) = (c768 a b) := tc_sym (p36293 a b)
theorem p36295 : (c2913 a b) = (c6688 a b) := tc_sym (p36267 a b)
theorem p36296 : (c2322 a b) = (c6687 a b) := tc_col a b (p36295 a b) (p18408 a b) (p26688 a b)
theorem p36297 : (c6687 a b) = (c2322 a b) := tc_sym (p36296 a b)
theorem p36298 : (c6034 a b) = (c6168 a b) := tc_sym (p36273 a b)
theorem p36299 : (c6033 a b) = (c6125 a b) := tc_col a b (p36298 a b) (p24183 a b) (p24544 a b)
theorem p36300 : (c6125 a b) = (c6033 a b) := tc_sym (p36299 a b)
theorem p36301 : (c6034 a b) = (c6168 a b) := tc_sym (p36273 a b)
theorem p36302 : (c2122 a b) = (c6169 a b) := tc_col a b (p36301 a b) (p24350 a b) (p24545 a b)
theorem p36303 : (c6169 a b) = (c2122 a b) := tc_sym (p36302 a b)
theorem p36304 : (c2309 a b) = (c5446 a b) := tc_sym (p36279 a b)
theorem p36305 : (c2308 a b) = (c5445 a b) := tc_col a b (p36304 a b) (p7313 a b) (p21088 a b)
theorem p36306 : (c5445 a b) = (c2308 a b) := tc_sym (p36305 a b)
theorem p36307 : (c2898 a b) = (c6243 a b) := tc_sym (p36282 a b)
theorem p36308 : (c2897 a b) = (c2883 a b) := tc_col a b (p36307 a b) (p9544 a b) (p25516 a b)
theorem p36309 : (c2883 a b) = (c2897 a b) := tc_sym (p36308 a b)
theorem p36310 : (c2897 a b) = (c2883 a b) := tc_sym (p36309 a b)
theorem p36311 : (c2898 a b) = (c6243 a b) := tc_sym (p36282 a b)
theorem p36312 : (c2898 a b) * TCGen.eval a b TCGen.b = (c6792 a b) := tc_cong a b (p36311 a b) (p27352 a b) rfl
theorem p36313 : (c6792 a b) * TCGen.eval a b TCGen.B = (c2898 a b) := tc_inv a b (p36312 a b)
theorem p36314 : (c3743 a b) = (c4915 a b) := tc_sym (p36285 a b)
theorem p36315 : (c3510 a b) = (c4914 a b) := tc_col a b (p36314 a b) (p12380 a b) (p16802 a b)
theorem p36316 : (c4914 a b) = (c3510 a b) := tc_sym (p36315 a b)
theorem p36317 : (c804 a b) = (c7078 a b) := tc_sym (p36291 a b)
theorem p36318 : (c804 a b) * TCGen.eval a b TCGen.A = (c7077 a b) := tc_cong a b (p36317 a b) (p28240 a b) rfl
theorem p36319 : (c7077 a b) * TCGen.eval a b TCGen.a = (c804 a b) := tc_inv a b (p36318 a b)
theorem p36320 : (c768 a b) = (c7502 a b) := tc_sym (p36294 a b)
theorem p36321 : (c769 a b) = (c7501 a b) := tc_col a b (p36320 a b) (p2271 a b) (p33189 a b)
theorem p36322 : (c7501 a b) = (c769 a b) := tc_sym (p36321 a b)
theorem p36323 : (c2322 a b) = (c6687 a b) := tc_sym (p36297 a b)
theorem p36324 : (c470 a b) = (c6672 a b) := tc_col a b (p36323 a b) (p7347 a b) (p26686 a b)
theorem p36325 : (c6672 a b) = (c470 a b) := tc_sym (p36324 a b)
theorem p36326 : (c6033 a b) = (c6125 a b) := tc_sym (p36300 a b)
theorem p36327 : (c6032 a b) = (c6078 a b) := tc_col a b (p36326 a b) (p24181 a b) (p24423 a b)
theorem p36328 : (c6078 a b) = (c6032 a b) := tc_sym (p36327 a b)

end BurnsideFiniteness.B24
